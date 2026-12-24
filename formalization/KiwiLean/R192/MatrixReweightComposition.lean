module

public import KiwiLean.R192.ResolventMonotonicity

@[expose] public section

/-! # Composition and simultaneous change of basis for the matrix resolvent -/

namespace KiwiLean.R192.MatrixReweightComposition

open Matrix ResolventMonotonicity
open scoped MatrixOrder
noncomputable section
variable {n : ℕ}

theorem denominator_reweight_mul {a b : ℝ} (hb : 0 < b)
    {X : Mat n} (hx : 0 ≤ X) (hx' : X ≤ 1) :
    denominator a (reweight b X) * denominator b X = denominator (a * b) X := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (denominator_positive hb hx hx').isUnit
  conv_lhs =>
    rw [denominator, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
      reweight_eq_fraction hb hx hx', Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  unfold denominator
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem reweight_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {X : Mat n} (hx : 0 ≤ X) (hx' : X ≤ 1) :
    reweight a (reweight b X) = reweight (a * b) X := by
  obtain ⟨hlo, hhi⟩ := reweight_mem_interval hb hx hx'
  rw [reweight_eq_fraction ha hlo hhi, reweight_eq_fraction (mul_pos ha hb) hx hx',
    ← denominator_reweight_mul hb hx hx', Matrix.mul_inv_rev, reweight_eq_fraction hb hx hx', mul_assoc]

theorem denominator_conjugation (a : ℝ) (U W X : Mat n) (h : U * W = 1) :
    denominator a (U * X * W) = U * denominator a X * W := by
  unfold denominator
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, mul_one, h]

theorem reweight_conjugation {a : ℝ} (ha : 0 < a) (U W : Mat n)
    {X : Mat n} (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hconj : 0 ≤ U * X * W) (hconj' : U * X * W ≤ 1)
    (hUW : U * W = 1) (hWU : W * U = 1) :
    reweight a (U * X * W) = U * reweight a X * W := by
  have hWinv : W⁻¹ = U := Matrix.inv_eq_left_inv hUW
  have hUinv : U⁻¹ = W := Matrix.inv_eq_left_inv hWU
  rw [reweight_eq_fraction ha hconj hconj', reweight_eq_fraction ha hx hx',
    denominator_conjugation a U W X hUW, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    hWinv, hUinv]
  simp only [mul_assoc, ← mul_assoc W U, hWU, one_mul]

end
end KiwiLean.R192.MatrixReweightComposition
