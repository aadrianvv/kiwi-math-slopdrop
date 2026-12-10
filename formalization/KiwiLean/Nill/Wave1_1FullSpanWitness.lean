import KiwiLean.Nill.Wave1_1HomogenizedSlice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Set Matrix
namespace KiwiLean.Wave1_1

/-- Full affine span supplies a nonzero homogenized simplex determinant
among the actual generating vertices, in every orthonormal chart. -/
theorem exists_nondegenerate_vertex_matrix {E I J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] (b : OrthonormalBasis I ℝ E) (v : J → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ s : Option I → J, Matrix.det
      (fun i j => i.elim (1 : ℝ) (fun k => b.repr (v (s j)) k) :
        Matrix (Option I) (Option I) ℝ) ≠ 0 := by
  classical
  obtain ⟨T,hT,hAe,hI⟩ := exists_affineIndependent ℝ E (range v)
  let : Fintype T := ((finite_range v).subset hT).fintype
  have hn : T.Nonempty := by
    by_contra! hh
    rw [hh,show affineSpan ℝ (∅ : Set E) = ⊥ by simp] at hAe
    have no : (↑(affineSpan ℝ (range v)) : Set E).Nonempty :=
      (range_nonempty v).mono (subset_affineSpan ℝ _)
    rw [← hAe] at no
    exact no.ne_empty (AffineSubspace.bot_coe ..)
  have : Nonempty T := hn.to_subtype
  have ht : vectorSpan ℝ (range ((↑) : T → E)) = ⊤ := by
    rw [Subtype.range_coe,← direction_affineSpan,hAe,← affineSpan_convexHull,
      direction_affineSpan,hspan]
  have hcd : Fintype.card (Option I) = Fintype.card T := by
    have h := hI.finrank_vectorSpan_add_one
    rw [ht,finrank_top] at h
    rw [Fintype.card_option,← h,Module.finrank_eq_card_basis b.toBasis]
  let e := Fintype.equivOfCardEq hcd
  have Hv (i : Option I) : ∃ j, v j = (e i:E) := hT (e i).property
  choose s hs using Hv
  have hvi : AffineIndependent ℝ (v ∘ s) := by
    have he : (v ∘ s) = ((↑) : T → E) ∘ e := funext hs
    rw [he,affineIndependent_equiv]
    exact hI
  let M : Matrix (Option I) (Option I) ℝ := fun i j =>
    i.elim 1 (fun k => b.repr (v (s j)) k)
  have hM : LinearIndependent ℝ M.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have h₀ : ∑ j, w j = 0 := by
      have H := congrFun hw none
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at H
      change ∑ j, w j * M none j = 0 at H
      simpa [M] using H
    have h₁ : ∑ j, w j • v (s j) = 0 := by
      apply b.repr.injective
      ext k
      have H := congrFun hw (some k)
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at H
      change ∑ j, w j * M (some k) j = 0 at H
      simpa [M,map_sum,map_smul,Finset.sum_apply,smul_eq_mul] using H
    exact hvi.eq_zero_of_sum_eq_zero h₀ h₁ i (Finset.mem_univ _)
  exact ⟨s, isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_col_iff_isUnit.mp hM))⟩

#print axioms exists_nondegenerate_vertex_matrix
end KiwiLean.Wave1_1
