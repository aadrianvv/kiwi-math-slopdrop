import KiwiLean.R412.ShortColours

/-!
# R412: the exact cluster labels and oriented ports

Use actual connected-component names for the old short graph.
Their number is at most the number of the original vertices.
The incidence endpoint of a directed seam is the auxiliary
graph leaf at the specified endpoint of its physical interval.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

def component (H : Diagram V E) (S : Finset E) (x : V) := {y | H.Linked S x y}

abbrev Bases (H : Diagram V E) (S : Finset E) := ↥(Set.range (H.component S))

theorem component_iff (H : Diagram V E) (S : Finset E) (u v : V) :
    H.component S u = H.component S v ↔ H.Linked S u v := by
  constructor
  · intro h
    change v ∈ H.component S u
    rw [h]; exact Linked.refl _
  intro h
  exact Set.ext fun _ => ⟨fun k => h.symm.trans k,fun k => h.trans k⟩

def shades (H : Diagram V E) (S : Finset E) : H.Shades S (H.Bases S) where
  paint x := ⟨H.component S x,x,rfl⟩
  tie _ he := Subtype.ext ((H.component_iff S _ _).mpr (Linked.edge he))

theorem paint_iff (H : Diagram V E) (S : Finset E) (u v : V) :
    (H.shades S).paint u = (H.shades S).paint v ↔ H.Linked S u v := by
  rw [← H.component_iff,Subtype.ext_iff]
  rfl

theorem paint_onto (H : Diagram V E) (S : Finset E) :
    Function.Surjective (H.shades S).paint := by
  rintro ⟨_,u,rfl⟩
  exact ⟨u,rfl⟩

theorem colors_le [Fintype V] (H : Diagram V E) (S : Finset E) :
    Fintype.card (H.Bases S) ≤ Fintype.card V :=
  Fintype.card_le_of_surjective _ (H.paint_onto S)

def ends (H : Diagram V E) (w : E → ℝ) (S : Finset E) :
    Links (V ⊕ ↥(H.deleted w S)) (Long S) where
  src l := .inl (H.src l.val)
  dst l := .inl (H.dst l.val)

def port (H : Diagram V E) (w : E → ℝ) (S : Finset E) (d : Tripling.Dir (Long S)) :
    H.Pegs w S := Tripling.side (H.ends w S) d.1 d.2

theorem Shades.port (A : H.Shades S C) (d : Tripling.Dir (Long S)) :
    A.peg (H.port O.length S d) = (Tripling.links A.links).src d := by
  rcases d with ⟨⟨l,k⟩,s⟩
  fin_cases k <;> cases s <;> rfl

theorem true_cluster {w : E → ℝ} (H : Diagram V E) (S : Finset E)
    (u v : V ⊕ ↥(H.deleted w S)) :
    (H.shades S).paint (H.home (H.deleted w S) u) =
      (H.shades S).paint (H.home (H.deleted w S) v) ↔
      (H.stub (H.deleted w S)).Linked S u v := by
  rw [H.paint_iff]
  refine ⟨fun h => ?_,fun h => h.project⟩
  let D := H.deleted w S
  have tied (x : V ⊕ D) : (H.stub D).Linked S x (.inl (H.home D x)) := by
    rcases x with x|⟨a,ha⟩
    · exact .refl _
    have hl : (H.stub D).Linked S ((H.stub D).src a) ((H.stub D).dst a) :=
      .edge (mem_sdiff.mp ha).1
    rw [H.stub_leaf D ha] at hl
    exact hl.symm
  have hp := (H.priced_iff w S _ _).mpr h
  have hd : Disjoint (H.priced w S) D :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  exact (tied u).trans ((hp.keep (H.priced_spec w S).2.1 hd).trans (tied v).symm)

end Diagram
end KiwiLean.R412.Routing
