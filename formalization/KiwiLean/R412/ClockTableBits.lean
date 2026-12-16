import KiwiLean.R412.ClockTrimBits
import KiwiLean.R412.RationalLevel

/-!
# R412: the second-order grid of a tapered clock transition

The scale multiplies retained values, never earlier distances.
Earlier distances only enter extrema and differences. All stages
therefore fit the square of a *single* common denominator; one
magnitude bit per stage covers even arbitrary colorings.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Threshold MeshRat

def reachBits (b l : ℕ) := b + (b+1+(2*l+1))

namespace Table
variable {X I : Type*} [DecidableEq X] {Q : Table X} {R : Weights I X} {θ s : ℚ} {d b j : ℕ}

lemma raw_grid (hm : ∀ x y, MeshRat d b (Q.metric x y)) (ht : MeshRat d b θ) (u x : X) :
    MeshRat d b (Q.raw θ u x) := MeshRat.wall hm ht _ _

lemma endpoints (hm : ∀ x y, MeshRat d b (Q.metric x y)) (ht : MeshRat d b θ)
    (R : Weights I X) (z : X) (i : I) :
    MeshRat d b ((Q.marks R z θ).lo i) ∧ MeshRat d b ((Q.marks R z θ).hi i) := by
  have he (x : X) : MeshRat d b (Q.own θ x) := raw_grid hm ht _ _
  refine ⟨?_,MeshRat.high he z _⟩
  simp only [marks,lower]
  split
  · exact MeshRat.low he z _
  exact zero

lemma retained_grid (hm : ∀ x y, MeshRat d b (Q.metric x y)) (ht : MeshRat d b θ)
    (hs : MeshRat d b s) (R : Weights I X) (z : X) (B : ℚ) (u x : X) :
    MeshRat (d*d) (reachBits b R.labels.card)
      ((Q.marks R z θ).profile 0 θ B s (Q.raw θ u x)) := by
  have he := endpoints hm ht R z
  exact hs.mul (trim_sum (D := Q.marks R z θ) zero ht (fun i _ => (he i).1)
    (fun i _ => (he i).2) (raw_grid hm ht u x) (Subset.refl _) B)

variable [Fintype X]

lemma value_grid (hm : ∀ x y, MeshRat d b (Q.metric x y)) (ht : MeshRat d b θ)
    (hs : MeshRat d b s) (hf : ∀ x y, MeshRat d b (Q.profile x y))
    (hp : ∀ x y, MeshRat (d*d) (reachBits b R.labels.card+j) (Q.previous x y))
    (z : X) (B : ℚ) (u x : X) :
    MeshRat (d*d) (reachBits b R.labels.card+j) (Q.value R z θ B s u x) := by
  have hh : MeshRat (d*d) (reachBits b R.labels.card+j) (s*θ) :=
    (hs.mul ht).mono (by unfold reachBits; omega)
  exact ((retained_grid hm ht hs R z B u x).mono (Nat.le_add_right ..)).smaller
    ((MeshRat.wall hp hh _ _).smaller (MeshRat.wall
      (fun a c => (hf a c).twice.mono (by unfold reachBits; omega)) hh _ _))

end Table

namespace Layer
variable {X T I : Type*} [Fintype X] [DecidableEq X] [Fintype T]
    {M d b j : ℕ} {Q : Layer X T} {R : Weights I X} {θ s : ℚ}

theorem dist_grid (hm : ∀ t x y, MeshRat d b (Q.path t x y)) (ht : MeshRat d b θ)
    (hs : MeshRat d b s) (hf : ∀ x y, MeshRat d b (Q.profile x y))
    (hp : ∀ x y, MeshRat (d*d) (reachBits b R.labels.card+j) (Q.previous x y))
    (c : Colors X T M) (z : X) (B : ℚ) (x y : X) :
    MeshRat (d*d) (reachBits b R.labels.card+j+1) (Q.dist c R z θ B s x y) := by
  apply MeshRat.sup
  intro k _
  rcases k with _|(_|i)
  · exact (hp x y).mono (Nat.le_succ _)
  · exact (hf x y).twice.mono (by unfold reachBits; omega)
  have he (w : X) : MeshRat (d*d) (reachBits b R.labels.card+j) (Q.bump c R z θ B s i w) :=
    Table.value_grid (Q := Q.patch c i.1 i.2.1 i.2.2.1 i.2.2.2.1)
      (hm i.1) ht hs hf hp z B i.2.2.2.2 w
  exact ((he x).sub (he y)).absolute

end Layer
#print axioms Table.retained_grid
#print axioms Layer.dist_grid
end KiwiLean.R412.Bump.Exact
