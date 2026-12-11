import KiwiLean.PermutationCompression.Wave42_6Correlation
import KiwiLean.PermutationCompression.Wave42_6OpNorm

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def fSq (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) : ℝ :=
  ∑ j : ι, ‖T (b j)‖^2

theorem norm_sq_le_fSq (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    ‖T‖^2 ≤ fSq b T := by
  have H0 : 0 ≤ fSq b T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B : ‖T‖ ≤ Real.sqrt (fSq b T) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro x hx
    have EX : T x = ∑ i : ι, ⟪b i,x⟫ • T (b i) := by
      conv_lhs => rw [← b.sum_repr' x]
      simp only [map_sum,map_smul]
    have C := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => ‖⟪b i,x⟫‖) (fun i => ‖T (b i)‖)
    rw [b.sum_sq_norm_inner_right,hx,one_pow,Real.sqrt_one,one_mul] at C
    rw [EX]
    calc
      _ ≤ ∑ i : ι, ‖⟪b i,x⟫ • T (b i)‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖⟪b i,x⟫‖*‖T (b i)‖ := by simp only [norm_smul]
      _ ≤ _ := C
  exact (sq_le_sq' (by linarith [norm_nonneg T, Real.sqrt_nonneg (fSq b T)]) B).trans_eq
    (Real.sq_sqrt H0)

theorem fSq_eq_entries (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    fSq b T = ∑ j : ι, ∑ i : ι, (⟪b i,T (b j)⟫)^2 := by
  unfold fSq
  exact Finset.sum_congr rfl fun j _ => (b.sum_sq_inner_right _).symm

#print axioms norm_sq_le_fSq
end KiwiLean.Wave42_6
