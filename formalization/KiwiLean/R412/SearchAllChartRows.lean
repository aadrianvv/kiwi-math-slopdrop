import KiwiLean.R412.SearchRawWords
import KiwiLean.R412.SuppressionQuotient

/-! Full finite route rows for the random clock, not only the two local
LP cases. All stored link orders depend only on the fixed shape. Directional
endpoint pairs and every repeated leg agree with the semantic plan on
exactly the same raw names; overlapping charts are not identified. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive
variable {X : Type} {h : ℕ} (b : Shape h)

def legalTurns (l : b.RawRays) : List b.RawRays → b.RawRays → Bool
  | [],f => decide (b.ends.dst l=b.ends.src f ∧ b.ends.src l≠b.ends.dst f)
  | a::v,f => decide (b.ends.dst l=b.ends.src a ∧ b.ends.src l≠b.ends.dst a) && legalTurns a v f

theorem legalTurns_exact (l f : b.RawRays) (v : List b.RawRays) :
    b.legalTurns l v f=true ↔ Interior.legal b.ends.next l v f := by
  induction v generalizing l with
  | nil => exact decide_eq_true_iff
  | cons a v ih =>
    simp only [legalTurns,Bool.and_eq_true,decide_eq_true_iff,Interior.legal,ih]; rfl

def pathBit (tag : b.Points (X := X) → b.Palette) (x y : b.Points (X := X)) : Route b.RawRays → Bool
  | .stay => b.routeRead tag x y none
  | .single l => b.routeRead tag x y (some l)
  | .many a v d => decide (b.ends.src a=tag x ∧ b.ends.dst d=tag y) && b.legalTurns a v d

theorem pathBit_exact (tag : b.Points (X := X) → b.Palette) (ok : b.PlanChecks tag)
    (x y : b.Points (X := X)) (r : Route b.RawRays) :
    b.pathBit tag x y r=true ↔ (b.makeAtlas tag ok).path x y r := by
  cases r with
  | stay | single => exact decide_eq_true_iff
  | many a v d => simp only [pathBit,Bool.and_eq_true,decide_eq_true_iff,b.legalTurns_exact,and_assoc]; rfl

abbrev farPeg (l : b.RawRays) : b.Points (X := X) := b.here (b.dual l)

namespace WordOrder
variable {b} (s : b.WordOrder)
def arm (l : b.RawRays) (x y : b.Points (X := X)) := s.block (b.ends.src l) (s.except l) x y

def cross (l f : b.RawRays) : ChartWord (b.Points (X := X)) b.Cells :=
  (s.short (b.ends.dst l)).map (fun e => b.routeLeg e (b.farPeg l) (b.here f))

def inner (l : b.RawRays) : List b.RawRays → b.RawRays → ChartWord (b.Points (X := X)) b.Cells
  | [],f => s.cross l f
  | a::v,f => s.cross l a ++ [b.routeLeg a.1.val (b.here a) (b.farPeg a)] ++ inner a v f

def full (tag : b.Points (X := X) → b.Palette) (x y : b.Points (X := X)) : Route b.RawRays → ChartWord (b.Points (X := X)) b.Cells
  | .stay => s.localWord tag x y none
  | .single l => s.localWord tag x y (some l)
  | .many l v f =>
    (s.arm l x (b.here l) ++ [b.routeLeg l.1.val x (b.farPeg l)]) ++ s.inner l v f ++
      ([b.routeLeg f.1.val (b.here f) y] ++ s.arm (b.dual f) (b.farPeg f) y)
end WordOrder

variable (tag : b.Points (X := X) → b.Palette) (ok : b.PlanChecks tag)

theorem allParts_exact (x y : b.Points (X := X)) (r : Route b.RawRays) :
    (b.standardWords.full tag x y r).parts = (b.makePlan tag ok).parts x y r := by
  let P := b.makePlan tag ok
  let A := b.makeAtlas tag ok
  have ar (l : b.RawRays) (x y : b.Points (X := X)) : b.standardWords.arm l x y=P.side l x y := by
    have ex : b.standardWords.except l = ((StarData.outgoing A (A.graph.src l)).erase l).toList := by
      apply congrArg Finset.toList; ext q
      simp only [mem_erase,StarData.outgoing,mem_filter,mem_univ,true_and]; rfl
    simp only [WordOrder.arm,WordOrder.block,StarPlan.side,StarPlan.block,StarPlan.shortWord,ex]; rfl
  have mid (l : b.RawRays) (v : List b.RawRays) (f : b.RawRays) : b.standardWords.inner l v f=P.middle l v f := by
    induction v generalizing l with
    | nil => rfl
    | cons a v ih => simp only [WordOrder.inner,StarPlan.middle,ih]; rfl
  cases r with
  | stay => exact b.localParts_exact tag ok x y none
  | single l => exact b.localParts_exact tag ok x y (some l)
  | many l v f =>
    change (b.standardWords.full tag x y (.many l v f)).parts=(P.word x y (.many l v f)).parts
    apply congrArg ChartWord.parts
    simp only [WordOrder.full,StarPlan.word,StarPlan.start,StarPlan.stop,ar,mid]; rfl

/-- The scan is finite even on bad rows. -/
def chartSet (hostRoutes : Finset (Route b.RawRays)) (x y : b.Points (X := X)) :=
  hostRoutes.filter (fun r => b.pathBit tag x y r = true)

theorem chartSet_exact (x y : b.Points (X := X)) :
    b.chartSet tag (Route.candidates b.RawRays) x y=(b.makeAtlas tag ok).choices x y := by
  ext r
  simp only [chartSet,Atlas.choices,mem_filter,b.pathBit_exact tag ok]

#print axioms chartSet_exact
#print axioms allParts_exact
end KiwiLean.R412.Routing.Diagram.Search.Shape
