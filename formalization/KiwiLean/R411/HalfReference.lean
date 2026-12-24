import KiwiLean.R411.MiddleOrders

/-! # Retaining the Stirling square root in the forward product -/
namespace KiwiLean.R411.Half
open Real Middle Spline

variable {n k : ℕ}

theorem scaled_sigma (hn : 0 < n) :
    Real.exp (-0.066 * k) * (√(n:ℝ))^((k:ℝ)/n) ≤
      (4/(π*n))^k * sigma n ^ ((k:ℝ)/n) := by
  have he : Real.exp (-0.066) ≤ (4/(π*n)) * (2*n/2.719) := by
    rw [show (4/(π*n)) * (2*n/2.719) = 8/(π*2.719) by field_simp; norm_num, Real.exp_neg,
      ← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.066),pi_lt_d4]
  have hh := Real.rpow_le_rpow (by positivity) (sigma_stirling_lower hn)
    (show 0 ≤ (k:ℝ)/n by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.rpow_natCast] at hh
  rw [mul_comm (-0.066:ℝ), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (by positivity)) ?_
  rw [mul_pow,mul_assoc,mul_comm ((2*(n:ℝ)/2.719)^k)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem scaled_reference (hk : 0 < k) (hu : 2*k ≤ n) :
    0.49 * Real.exp (-0.073*H n k) * (√(n:ℝ))^((k:ℝ)/n) ≤ reference n k * √(k:ℝ) := by
  have hn : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hb := binomRatio_pos k
  let X := (√(n:ℝ))^((k:ℝ)/n)
  rw [reference,mul_div_right_comm]
  change _ ≤ Middle.weight n k * _ * _
  calc
    _ = 1/2 * (0.98 * Real.exp (-0.073*H n k)) * X := by unfold X; ring
    _ ≤ binomRatio k * √(k:ℝ) * (Real.exp (-0.066*k)*Real.exp (fwd n k)) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul (binomRatio_lower hk) (forward_exp hn hu)
        (by positivity) (by positivity)) (by unfold X; positivity)
    _ = binomRatio k * √(k:ℝ) * ((Real.exp (-0.066*k) * X)*Real.exp (fwd n k)) := by ring
    _ ≤ binomRatio k * √(k:ℝ) *
        ((4/(π*n))^k * sigma n ^ ((k:ℝ)/n) * Real.exp (fwd n k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (scaled_sigma hn)
        (by positivity)) (by positivity)
    _ = (4/(π*n))^k * binomRatio k * Real.exp (fwd n k) * sigma n ^ ((k:ℝ)/n) *
        √(k:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (forward_product hn hu) (by positivity)) (by positivity)

#print axioms scaled_reference
end KiwiLean.R411.Half
