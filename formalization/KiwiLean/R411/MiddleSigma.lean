import KiwiLean.R411.MiddleSteps

/-! # Factorial contributions in the two product bounds -/
namespace KiwiLean.R411.Middle
open Real Spline

variable {n k r : ℕ}

theorem forward_sigma (hn : 0 < n) :
    Real.exp (-0.066 * k) ≤ (4/(π*n))^k * sigma n ^ ((k:ℝ)/n) := by
  have he : Real.exp (-0.066) ≤ (4/(π*n)) * (2*n/2.719) := by
    rw [show (4/(π*n)) * (2*n/2.719) = 8/(π*2.719) by field_simp; norm_num, Real.exp_neg,
      ← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.066),pi_lt_d4]
  have hs : (2*(n:ℝ)/2.719)^n ≤ sigma n := by
    have hu : 1 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
      rw [one_pow]; exact_mod_cast hn)
    exact (le_mul_of_one_le_left (by positivity) hu).trans (sigma_stirling_lower hn)
  have hh := Real.rpow_le_rpow (by positivity) hs (show 0 ≤ (k:ℝ)/n by positivity)
  rw [← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_natCast] at hh
  rw [mul_comm (-0.066:ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (by positivity) he k).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hh (by positivity))

private theorem sigma_upper (hn : 0 < n) :
    sigma n ≤ √(2*n:ℝ) * (2*n/Real.exp 1)^n := by
  have hh : Stirling.stirlingSeq n ≤ 2 := by
    have hu := Stirling.stirlingSeq'_antitone (show 0 ≤ n-1 by omega)
    simp only [Function.comp_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,
      Nat.zero_add,Stirling.stirlingSeq_one] at hu
    refine hu.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_lt_d9, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_nonneg (2:ℝ)]
  rw [Stirling.stirlingSeq,div_le_iff₀ (by positivity)] at hh
  unfold sigma
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [mul_div_assoc,mul_pow,show (2:ℝ)^n = 2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hn]]
  exact le_of_eq (by ring)

private theorem sqrt_bound (hr : 50 ≤ r) (hu : 2*r ≤ n) :
    (√(2*n:ℝ))^((r:ℝ)/n) ≤ √(r:ℝ) := by
  have hn : 0 < n := by omega
  have hr' : 0 < r := by omega
  have h : Real.log 2 + 2 ≤ Real.log (r:ℝ) := by
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log (by positivity),Real.exp_log (by positivity),
      show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have hr50 : (50:ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/r by positivity)
  have he : (r:ℝ)/n*(Real.log n - Real.log r) ≤ 1 := by
    rw [Real.log_div (by positivity) (by positivity)] at h1
    refine le_trans (mul_le_mul_of_nonneg_left (h1.trans (sub_le_self _ zero_le_one))
      (show 0 ≤ (r:ℝ)/n by positivity)) ?_
    exact le_of_eq (by field_simp)
  have h2 := mul_le_mul_of_nonneg_right (ratio_half hn hu)
    (add_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      (Real.log_nonneg (by exact_mod_cast hr' : (1:ℝ) ≤ r)))
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith only [he,h2,h]

theorem backward_sigma (hr : 50 ≤ r) (hu : 2*r ≤ n) :
    Real.exp (-0.145 * r) * sigma n ^ ((r:ℝ)/n) ≤ (2*n/π)^r * √(r:ℝ) := by
  have hn : 0 < n := by omega
  have he : Real.exp (-0.145) * (2*n/Real.exp 1) ≤ 2*n/π := by
    have h : π ≤ Real.exp (1+0.145) := by
      refine le_trans pi_lt_d4.le (le_trans ?_
        (Real.sum_le_exp_of_nonneg (by norm_num) 9))
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [Real.exp_add] at h
    rw [Real.exp_neg, inv_mul_eq_div,div_div]
    exact div_le_div_of_nonneg_left (by positivity) pi_pos h
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hh := Real.rpow_le_rpow hs.le (sigma_upper hn) (show 0 ≤ (r:ℝ)/n by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), Real.rpow_natCast, mul_comm] at hh
  rw [mul_comm (-0.145:ℝ), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he r) (sqrt_bound hr hu)
    (by positivity) (by positivity)

#print axioms forward_sigma
#print axioms backward_sigma
end KiwiLean.R411.Middle
