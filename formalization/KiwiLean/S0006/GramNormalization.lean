import KiwiLean.S0006.InverseGram

/-! Exact radial normalization for a random matrix written in unit columns
and positive radii.  In particular the entries must be divided, not multiplied,
by their chi radii. All identities are deterministic. -/
namespace KiwiLean.S0006
open Matrix
open scoped BigOperators InnerProductSpace Matrix
variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma gram_scale_columns (w : ι → F) (D : ι → ℝ) :
    Matrix.gram ℝ (fun i => D i • w i) =
      Matrix.diagonal D * Matrix.gram ℝ w * Matrix.diagonal D := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Matrix.gram_apply,real_inner_smul_left,real_inner_smul_right]
  ring

lemma inverseGramQ_smul_vector (w : ι → F) (h : ι → ℝ) (t : ℝ) :
    inverseGramQ w (t • h) = t^2 * inverseGramQ w h := by
  simp only [inverseGramQ,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma inverseGramQ_scale_columns (w : ι → F) (h D : ι → ℝ) (hD : ∀ i, D i ≠ 0) :
    inverseGramQ (fun i => D i • w i) h = inverseGramQ w (fun i => h i / D i) := by
  have invD : (Matrix.diagonal D)⁻¹ = Matrix.diagonal (fun i => (D i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [mul_inv_cancel₀ (hD _)] using (Matrix.diagonal_one : Matrix.diagonal (1 : ι → ℝ) = 1)
  have mv (v : ι → ℝ) : Matrix.diagonal (fun i => (D i)⁻¹) *ᵥ v = fun i => v i / D i := by
    ext i
    rw [Matrix.mulVec_diagonal,div_eq_mul_inv,mul_comm]
  unfold inverseGramQ
  rw [gram_scale_columns,Matrix.mul_inv_rev,Matrix.mul_inv_rev,invD]
  simp only [← Matrix.mulVec_mulVec,mv,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- In the manuscript's notation, if G_i = D_i W_i, then
Q_W(√m h / D) = m Q_G(h).  This is the deterministic equality of (3). -/
theorem inverseGramQ_chi_normalization (w : ι → F) (h D : ι → ℝ) (hD : ∀ i, D i ≠ 0)
    {m : ℝ} (hm : 0 ≤ m) :
    inverseGramQ w (fun i => Real.sqrt m * h i / D i) =
      m * inverseGramQ (fun i => D i • w i) h := by
  have hh : (fun i => Real.sqrt m * h i / D i) = Real.sqrt m • (fun i => h i / D i) := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul]; ring
  rw [hh,inverseGramQ_smul_vector,Real.sq_sqrt hm,inverseGramQ_scale_columns w h D hD]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.inverseGramQ_chi_normalization
