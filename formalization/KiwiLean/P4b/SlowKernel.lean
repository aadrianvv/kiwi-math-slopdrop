import KiwiLean.P4b.TailBounds

/-! The slowly rescaled integrated Brownian covariance, with explicit
upper and lower bounds. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def slow (κ t : ℝ) := R (1/2) (2*κ*t)

theorem half_formula (t : ℝ) :
    R (1/2) t = (3*exp (-(1/2)*t) - exp (-(1/2)*t)^3)/2 := by
  have he : mode (1+1/2) t * mode (-1) t ^ 2 = mode (-(1/2)) t := by
    rw [sq, ← mode_sum, ← mode_sum]
    norm_num
  have he' : mode (1+1/2) t * mode (-1) t ^ 3 = mode (-(1+1/2)) t := by
    rw [pow_succ, ← mul_assoc, he, ← mode_sum]
    norm_num
  have he'' : mode (-(1/2)) t ^ 3 = mode (-(1+1/2)) t := by
    rw [pow_succ, sq, ← mode_sum, ← mode_sum]
    norm_num
  rw [R_tail (by norm_num : (0:ℝ) < 1/2)]
  unfold tailTerm tailPower
  rw [show (2:ℝ)+2*(1/2)=((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  change _ = (3*mode (-(1/2)) t - mode (-(1/2)) t ^ 3)/2
  push_cast
  linarith only [he, he', he'']

theorem slow_formula (κ t : ℝ) : slow κ t = (3*exp (-κ*t) - exp (-κ*t)^3)/2 := by
  rw [slow, half_formula, show -(1/2:ℝ)*(2*κ*t) = -κ*t by ring]

theorem slow_bounds {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    exp (-κ*t) ≤ slow κ t ∧ slow κ t ≤ 2*exp (-κ*t) ∧
      1-slow κ t ≤ 2*κ^2*t^2 := by
  have hp := Real.exp_pos (-κ*t)
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) ht)
  rw [slow_formula]
  have hq : (1-exp (-κ*t))^2 ≤ (κ*t)^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr he) _ 2
    linarith only [Real.add_one_le_exp (-κ*t)]
  refine ⟨?_,?_,?_⟩
  · have hs : exp (-κ*t)^2 ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hs hp.le]
  · linarith [show 0 < exp (-κ*t)^3 by positivity]
  linarith only [hq, mul_le_mul_of_nonneg_right he (sq_nonneg (1-exp (-κ*t))),
    sq_nonneg (κ*t)]

#print axioms slow_formula
#print axioms slow_bounds
end
end KiwiLean.P4b
