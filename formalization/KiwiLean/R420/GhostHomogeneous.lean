import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A fixed ambient polynomial representative space covers all active ray
subsets. Setting inactive variables to zero preserves degree and remains
surjective on homogeneous representatives. -/
noncomputable section
namespace KiwiLean.R420.Wall
open MvPolynomial
set_option autoImplicit false
variable {V W : Type*} {f : W → V} (hf : Function.Injective f)

theorem killCompl_hom {j : ℕ} {p : MvPolynomial V ℝ} (h : p.IsHomogeneous j) :
    (killCompl hf p).IsHomogeneous j := by
  classical
  let g : V → MvPolynomial W ℝ := fun i =>
    if hi : i ∈ Set.range f then X ((Equiv.ofInjective f hf).symm ⟨i,hi⟩) else 0
  have hg (i : V) : (g i).IsHomogeneous 1 := by
    unfold g
    split
    · exact isHomogeneous_X ℝ _
    · exact isHomogeneous_zero W ℝ 1
  change (aeval g p).IsHomogeneous j
  simpa only [one_mul] using h.aeval g hg

def ghostDegree (j : ℕ) :
    ↥(homogeneousSubmodule V ℝ j) →ₗ[ℝ] ↥(homogeneousSubmodule W ℝ j) :=
  ((killCompl hf).toLinearMap.comp (homogeneousSubmodule V ℝ j).subtype).codRestrict _
    (fun p => (mem_homogeneousSubmodule _ _).mpr
      (killCompl_hom hf ((mem_homogeneousSubmodule _ _).mp p.property)))

theorem ghostDegree_onto (j : ℕ) : Function.Surjective (ghostDegree hf j) := by
  intro p
  let q := rename f p.val
  have hq : q.IsHomogeneous j := ((mem_homogeneousSubmodule _ _).mp p.property).rename_isHomogeneous
  refine ⟨⟨q,(mem_homogeneousSubmodule _ _).mpr hq⟩,?_⟩
  apply Subtype.ext
  exact killCompl_rename_app hf p.val

theorem ghost_live (w : W) : killCompl hf (X (f w) : MvPolynomial V ℝ) = X w := by
  simpa only [rename_X] using killCompl_rename_app hf (X w : MvPolynomial W ℝ)

theorem ghost_dead (v : V) (h : v ∉ Set.range f) :
    killCompl hf (X v : MvPolynomial V ℝ) = 0 := by
  classical
  rw [killCompl,aeval_X,dite_eq_right h]

theorem ghost_support_form [Fintype W] [Fintype V] (t : V → ℝ) :
    killCompl hf (∑ v, t v • (X v : MvPolynomial V ℝ)) =
      ∑ w, t (f w) • (X w : MvPolynomial W ℝ) := by
  classical
  rw [map_sum]
  calc
    _ = ∑ v ∈ Finset.univ.image f, killCompl hf (t v • X v) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have nv : v ∉ Set.range f := by
        intro h
        obtain ⟨w,rfl⟩ := h
        exact hv (Finset.mem_image_of_mem f (Finset.mem_univ _))
      rw [map_smul,ghost_dead hf _ nv,smul_zero]
    _ = ∑ w, killCompl hf (t (f w) • X (f w)) := by
      rw [Finset.sum_image (fun _ _ _ _ e => hf e)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [map_smul,ghost_live hf]

#print axioms ghostDegree_onto
#print axioms ghost_support_form
end KiwiLean.R420.Wall
