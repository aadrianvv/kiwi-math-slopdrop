import KiwiLean.R404.TriangularFixedCircuitInterior
import KiwiLean.R404.TriangularArmTranslation

/-! Translate the fixed outer circuit so that the distinguished lattice
origin is outside its box. The existing wired-law moment and coupling
lemmas can then be used without weakening their layout hypotheses. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l : ℕ} (C : AnnularCandidate 0 l)

def translatedInterior (z : Site) : Set Site := {x | x-z ∈ C.inside}
def translatedBoundary (z : Site) : Set Site := {x | x-z ∈ C.boundary}

theorem translatedInterior_add_mem {z x : Site} :
    z+x ∈ C.translatedInterior z ↔ x ∈ C.inside := by
  change z+x-z ∈ C.inside ↔ _
  rw [show z+x-z = x by abel]

theorem translatedBoundary_add_mem {z x : Site} :
    z+x ∈ C.translatedBoundary z ↔ x ∈ C.boundary := by
  change z+x-z ∈ C.boundary ↔ _
  rw [show z+x-z = x by abel]

theorem translatedInterior_subset_box (z : Site) :
    C.translatedInterior z ⊆ boxAround z l := by
  intro x hx
  have H := C.inside_subset_box (show x-z ∈ C.inside from hx)
  change latticeDist z x ≤ l
  rw [← show z+0 = z from add_zero z, ← show z+(x-z) = x by abel, latticeDist_add_left]
  exact H

theorem translatedBoundary_far {z x : Site} (hx : x ∈ C.translatedBoundary z) :
    l/2 ≤ latticeDist z x := by
  have H := C.boundary_lower (show x-z ∈ C.boundary from hx)
  rw [← show z+0 = z from add_zero z, ← show z+(x-z) = x by abel, latticeDist_add_left]
  exact H

theorem box_subset_translatedInterior {z : Site} (hl : 20 ≤ l) :
    boxAround z (l/4) ⊆ C.translatedInterior z := by
  intro x hx
  change x-z ∈ C.inside
  apply C.inner_box_inside hl
  change latticeDist 0 (x-z) ≤ l/4
  rw [← latticeDist_add_left z,add_zero,show z+(x-z) = x by abel]
  exact hx

def translatedSingleGeometry (z : Site) (h0 : 0 ∉ boxAround z l) :
    ReservoirGeometry Unit where
  interior := fun _ => C.translatedInterior z
  boundary := fun _ => C.translatedBoundary z
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  boundary_visible := fun _ _ => Set.disjoint_left.mpr
    (fun _ hx hy => Set.disjoint_left.mp (C.val.inside_disjoint_vertices 0) hy hx)
  separates := by
    intro _ x y hx hxy hy
    have H := (adjacent_add_left_iff (-z) x y).mpr hxy
    have E : adjacent (x-z) (y-z) := by
      simpa only [sub_eq_add_neg,add_comm (-z)] using H
    exact C.val.adjacent_leave_inside hx E hy
  connected := by
    intro _ x y hx hy
    have H := (C.val.walk_vertices hx hy).add_left z
      (fun a ha => (C.translatedBoundary_add_mem (z := z) (x := a)).mpr ha)
    rwa [show z+(x-z) = x by abel,show z+(y-z) = y by abel] at H
  origin_visible := fun _ hx => h0 (C.translatedInterior_subset_box z hx)

#print axioms translatedSingleGeometry
end AnnularCandidate
end KiwiLean.R404.Triangular
