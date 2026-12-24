import KiwiLean.R412.SearchRawSigns
import KiwiLean.R412.SectorPlan

/-! # The uniform atlas and plan constructor on a guessed graph row
The only extra constructor laws are checked on finite raw tables:
simplicity of inter-chart links, colours at their gates, and flatness of the
endpoint projection. All true rows pass. No hidden vertex tags or ambient
geometric equality is supplied to the program. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive
variable {h : ℕ} (b : Shape h)

abbrev RawRays := {e : b.Cells // b.rawLong e=true} × Bool

def dual (l : b.RawRays) : b.RawRays := (l.1,!l.2)
def tailPeg (l : b.RawRays) := if l.2 then b.ruledTo l.1.val else b.ruledFrom l.1.val
def ends : Links b.Palette b.RawRays where
  src l := b.pegTag (b.tailPeg l)
  dst l := b.pegTag (b.tailPeg (b.dual l))

variable {X : Type} [Fintype X] [DecidableEq X]

def PlanChecks (tag : b.Points (X := X) → b.Palette) : Prop :=
  (∀ l m : b.RawRays, b.ends.src l = b.ends.src m → b.ends.dst l = b.ends.dst m → l=m) ∧
  (∀ l, tag (.inr (b.tailPeg l)) = b.ends.src l) ∧
  (∀ l m, b.ends.src l = b.ends.src m →
    b.localProject (X := X) l.1.val (.inr (b.tailPeg l)) =
      b.localProject l.1.val (.inr (b.tailPeg m)))

instance (tag : b.Points (X := X) → b.Palette) : Decidable (b.PlanChecks tag) := by
  unfold PlanChecks; infer_instance

def makeAtlas (tag : b.Points (X := X) → b.Palette) (p : b.PlanChecks tag) :
    Atlas (b.Points (X := X)) b.Palette b.RawRays where
  graph := b.ends
  tag := tag
  rev := b.dual
  rev_rev := by rintro ⟨u,i⟩; cases i <;> rfl
  src_rev _ := rfl
  simple := p.1
  gate l := .inr (b.tailPeg l)
  gate_tag := p.2.1

def makePlan (tag : b.Points (X := X) → b.Palette) (p : b.PlanChecks tag) :
    StarPlan (b.makeAtlas tag p) b.Cells where
  short c := univ.filter fun e => b.rawLong e = false ∧ b.active c e
  long l := l.1.val
  project := b.localProject
  reverse _ := rfl
  flat := p.2.2

def atlasPlan (tag : b.Points (X := X) → b.Palette) :
    Option (Σ A : Atlas (b.Points (X := X)) b.Palette b.RawRays, StarPlan A b.Cells) :=
  if p : b.PlanChecks tag then some ⟨b.makeAtlas tag p,b.makePlan tag p⟩ else none

end KiwiLean.R412.Routing.Diagram.Search.Shape

noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h)

def rayEquiv : P.shape.RawRays ≃ Rays (Incisions.intact P.short) where
  toFun l := (⟨l.1.val,(P.long_exact l.1.val).mp l.1.property⟩,l.2)
  invFun l := (⟨l.1.val,(P.long_exact l.1.val).mpr l.1.property⟩,l.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_base (l : P.shape.RawRays) :
    P.shape.tailPeg l = Sectors.base P.shapeTree (P.rayEquiv l) := by
  cases h : l.2
  · simp only [Shape.tailPeg,Sectors.base,rayEquiv,Equiv.coe_fn_mk,h,Bool.false_eq_true,ite_false]
    exact (P.orientedEnds l.1.val).1
  · simp only [Shape.tailPeg,Sectors.base,rayEquiv,Equiv.coe_fn_mk,h,ite_true]
    exact (P.orientedEnds l.1.val).2

theorem raw_src (l : P.shape.RawRays) :
    P.shape.ends.src l = P.colourName (P.run.oriented.atlas.graph.src (P.rayEquiv l)) := by
  change P.shape.pegTag (P.shape.tailPeg l) = _
  rw [P.raw_base,←P.node_tag]
  rfl

theorem raw_dst (l : P.shape.RawRays) :
    P.shape.ends.dst l = P.colourName (P.run.oriented.atlas.graph.dst (P.rayEquiv l)) :=
  P.raw_src (P.shape.dual l)

theorem raw_gate (l : P.shape.RawRays) :
    (Sum.inr (P.shape.tailPeg l) : P.shape.Points (X := X)) =
      P.run.oriented.atlas.gate (P.rayEquiv l) := by
  rw [P.run.oriented.gate,P.oriented_port,P.raw_base]

theorem checks_exact {tag : P.shape.Points (X := X) → P.shape.Palette}
    (ht : ∀ z, tag z=P.targetTag z) : P.shape.PlanChecks tag := by
  let T := P.run.oriented
  constructor
  · intro l m hl hm
    apply P.rayEquiv.injective
    apply T.atlas.simple
    · exact P.colourName_inj ((P.raw_src l).symm.trans (hl.trans (P.raw_src m)))
    exact P.colourName_inj ((P.raw_dst l).symm.trans (hm.trans (P.raw_dst m)))
  refine ⟨fun l => ?_,fun l m hl => ?_⟩
  · rw [ht,P.raw_gate,P.raw_src]
    exact congrArg P.colourName (T.atlas.gate_tag (P.rayEquiv l))
  have tags (k : P.shape.RawRays) :
      T.sectors.tag (P.shape.tailPeg k) = T.atlas.graph.src (P.rayEquiv k) := by
    apply P.colourName_inj
    rw [P.node_tag]
    exact P.raw_src k
  have same := P.colourName_inj ((P.raw_src l).symm.trans (hl.trans (P.raw_src m)))
  have ha : T.sectors.atNode (T.atlas.graph.src (P.rayEquiv l)) l.1.val :=
    T.sectors.goes (P.rayEquiv l)
  have he := (P.long_exact l.1.val).mp l.1.property
  apply congrArg Sum.inr
  rw [P.raw_port_end,P.raw_port_end,T.outward_end he ha (tags l),
    T.outward_end he ha ((tags m).trans same.symm)]

theorem decoded_plan [DecidableEq X] {tag : P.shape.Points (X := X) → P.shape.Palette}
    (ht : ∀ z, tag z=P.targetTag z) :
    P.shape.atlasPlan tag = some ⟨P.shape.makeAtlas tag (P.checks_exact ht),
      P.shape.makePlan tag (P.checks_exact ht)⟩ := by
  simp [Shape.atlasPlan,P.checks_exact ht]

#print axioms checks_exact
#print axioms decoded_plan
end KiwiLean.R412.Routing.Diagram.Search.Physical
