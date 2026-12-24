import KiwiLean.S0006.GramNormalization

/-! Orthogonal covariance of the inverse-Gram statistic for arbitrary mixed
columns. The totalized inverse gives the same identity even for singular matrices. -/
namespace KiwiLean.S0006
open Matrix
open scoped BigOperators InnerProductSpace Matrix
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def mixedColumns (w : ι → F) (U : Matrix ι ι ℝ) (i : ι) : F :=
  ∑ j, U j i • w j

omit [DecidableEq ι] in
lemma gram_mixedColumns (w : ι → F) (U : Matrix ι ι ℝ) :
    Matrix.gram ℝ (mixedColumns w U) = U.transpose * Matrix.gram ℝ w * U := by
  ext i j
  simp only [gram_apply,mixedColumns,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem inverseGramQ_orthogonal_columns (w : ι → F) (U : Matrix ι ι ℝ)
    (hoR : U.transpose*U=1) (hoL : U*U.transpose=1) (h : ι → ℝ) :
    inverseGramQ (mixedColumns w U) h = inverseGramQ w (U *ᵥ h) := by
  have invU : U⁻¹=U.transpose := Matrix.inv_eq_left_inv hoR
  have invT : U.transpose⁻¹=U := Matrix.inv_eq_left_inv hoL
  unfold inverseGramQ
  rw [gram_mixedColumns,Matrix.mul_inv_rev,Matrix.mul_inv_rev,invU,invT]
  simp only [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.inverseGramQ_orthogonal_columns
