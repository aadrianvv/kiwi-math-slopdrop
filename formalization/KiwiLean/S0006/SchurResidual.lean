import KiwiLean.S0006.InverseGram
import KiwiLean.S0006.GaussianResidual

/-! The diagonal inverse Gram statistic is exactly the reciprocal squared
Gaussian residual used in the sampled-span crossover proof. -/
namespace KiwiLean.S0006
open Set Matrix MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators InnerProductSpace
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma inverseGramQ_of_representer (w : ι → F) (hw : LinearIndependent ℝ w)
    (h : ι → ℝ) (z : F) (hz : z ∈ Submodule.span ℝ (range w))
    (he : ∀ i, ⟪w i,z⟫_ℝ = h i) : inverseGramQ w h = ‖z‖^2 := by
  rw [← Fintype.range_linearCombination] at hz
  obtain ⟨b,hb⟩ := hz
  have hgb : Matrix.gram ℝ w *ᵥ b = h := by
    funext j
    rw [← he j,← hb,Fintype.linearCombination_apply,inner_sum]
    simp only [Matrix.mulVec,dotProduct,Matrix.gram_apply,real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hd : IsUnit (Matrix.gram ℝ w).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hw)
  have heq : (Matrix.gram ℝ w)⁻¹ *ᵥ h = b := by
    rw [← hgb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  rw [← inverseGramQ_norm w hw h,heq,← hb,Fintype.linearCombination_apply]

def deletedSpan (w : ι → F) (i : ι) : Submodule ℝ F := Submodule.span ℝ (w '' {i}ᶜ)

theorem finrank_deletedSpan (w : ι → F) (hw : LinearIndependent ℝ w) (i : ι) :
    Module.finrank ℝ (deletedSpan w i) = Fintype.card ι - 1 := by
  let J := {j : ι // j ≠ i}
  have hw' : LinearIndependent ℝ (fun j : J => w j.1) := hw.comp _ Subtype.val_injective
  have he : w '' {i}ᶜ = range (fun j : J => w j.1) := by
    ext x; constructor
    · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨j.1,j.2,rfl⟩
  rw [deletedSpan,he,finrank_span_eq_card hw']
  simp [J,Fintype.card_subtype_compl]

variable [FiniteDimensional ℝ F]

/-- Deterministic Schur complement identity for the distinguished column i. -/
theorem inverseGramQ_diagonal_residual (w : ι → F) (hw : LinearIndependent ℝ w) (i : ι) :
    inverseGramQ w (Pi.single i (1:ℝ)) =
      (‖w i - (deletedSpan w i).starProjection (w i)‖^2)⁻¹ := by
  let S := deletedSpan w i
  let T := Submodule.span ℝ (range w)
  let r := w i - S.starProjection (w i)
  have hSS : S ≤ T := Submodule.span_le.mpr <| by
    rintro x ⟨j,_,rfl⟩
    exact Submodule.subset_span (mem_range_self j)
  have hrT : r ∈ T := T.sub_mem (Submodule.subset_span (mem_range_self i)) (hSS (S.starProjection_apply_mem _))
  have hr0 : r ≠ 0 := by
    intro h
    have eq : w i = S.starProjection (w i) := sub_eq_zero.mp h
    exact hw.notMem_span i (eq ▸ S.starProjection_apply_mem _)
  have hnorm : ‖r‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hr0)
  have hor : r ∈ Sᗮ := S.sub_starProjection_mem_orthogonal _
  have hii : ⟪w i,r⟫_ℝ = ‖r‖^2 := by
    calc _ = ⟪r + S.starProjection (w i),r⟫_ℝ := by dsimp [r]; rw [sub_add_cancel]
         _ = _ := by rw [inner_add_left,S.inner_right_of_mem_orthogonal (S.starProjection_apply_mem _) hor,
                         add_zero,real_inner_self_eq_norm_sq]
  let z := (‖r‖^2)⁻¹ • r
  have he j : ⟪w j,z⟫_ℝ = (Pi.single i (1:ℝ) : ι → ℝ) j := by
    by_cases hj : j=i
    · subst j; simp [z,real_inner_smul_right,hii,hnorm]
    · have hmem : w j ∈ S := Submodule.subset_span ⟨j,hj,rfl⟩
      simp [z,real_inner_smul_right,S.inner_right_of_mem_orthogonal hmem hor,
        Pi.single_eq_of_ne hj]
  rw [inverseGramQ_of_representer w hw _ z (T.smul_mem _ hrT) he]
  change ‖(‖r‖^2)⁻¹ • r‖^2 = (‖r‖^2)⁻¹
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),mul_pow]
  field_simp [hnorm]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.inverseGramQ_diagonal_residual
