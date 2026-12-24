import KiwiLean.P4a.KernelImpulse

/-! Single-channel covariance of the OU filter, as actual integrals over past
innovation ages. At positive lag only past noise contributes to both endpoints. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

variable {a l H t : ℝ}

theorem impulse_response_cross (ha : 0 < a) (hl : a < l) :
    (∫ u in Ioi (0 : ℝ), response a l u * impulse l u) = 1/(a+l) := by
  have hp := ha.trans hl
  simp_rw [impulse,mul_left_comm (response a l _)]
  rw [integral_const_mul]
  have hx := response_lag ha hl hp 0
  simp only [add_zero,mul_zero,exp_zero,mul_one] at hx
  rw [hx,← mul_div_assoc,Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

theorem response_integral (ha : 0 < a) (hl : a < l) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), response a l u * response a l (u+t)) = filterCov a l t := by
  have hp := ha.trans hl
  have hg := sub_pos.mpr hl
  have hs : 0 < l^2 - a^2 := by nlinarith
  have he (u : ℝ) :
      response a l u * response a l (u+t) = (√(2*l)/(l-a)) *
        (response a l u * exp (-a*(u+t)) - response a l u * exp (-l*(u+t))) := by
    rw [← mul_sub]
    exact mul_left_comm (response a l u) (√(2*l)/(l-a)) _
  simp_rw [he]
  rw [integral_const_mul,integral_sub (response_lag_integrable ha hl ha t)
    (response_lag_integrable ha hl hp t),response_lag ha hl ha,response_lag ha hl hp,filterCov]
  rw [mul_sub,div_mul_div_comm,div_mul_div_comm,← mul_assoc (√(2*l)) (√(2*l)),
    ← mul_assoc (√(2*l)) (√(2*l)),
    Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

theorem response_integrable (ha : 0 < a) (hl : a < l) (t : ℝ) :
    IntegrableOn (fun u ↦ response a l u * response a l (u+t)) (Ioi (0 : ℝ)) := by
  have he (u : ℝ) :
      response a l u * response a l (u+t) = (√(2*l)/(l-a)) *
        (response a l u * exp (-a*(u+t)) - response a l u * exp (-l*(u+t))) := by
    rw [← mul_sub]
    exact mul_left_comm (response a l u) (√(2*l)/(l-a)) _
  simp_rw [he]
  exact ((response_lag_integrable ha hl ha t).sub
    (response_lag_integrable ha hl (ha.trans hl) t)).const_mul _

def channel (H a w : ℝ) (n : ℕ) (u : ℝ) :=
  amplitude H a w n * response a (rate H n) u

theorem channel_integral (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (w t : ℝ) (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), channel H a w n u * channel H a w n (u+t)) = part H a w t n := by
  simp_rw [channel,mul_mul_mul_comm (amplitude H a w n) _ (amplitude H a w n)]
  rw [integral_const_mul,response_integral ha (ha'.trans_lt (rate_gt_one h₁ n)),part,pow_two]

theorem channel_regression (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (w : ℝ) (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), channel H a w n u * impulse (rate H n) u) = regression H a w n := by
  simp_rw [channel,mul_assoc]
  rw [integral_const_mul,impulse_response_cross ha (ha'.trans_lt (rate_gt_one h₁ n)),
    regression,mul_one_div]

theorem channel_reconstruction (h₀ : 1/2 < H) (h₁ : H < 1) (ht : 0 ≤ t) :
    HasSum (fun n ↦
      (∫ u in Ioi (0 : ℝ), channel H H (1/2) n u * channel H H (1/2) n (u+t)) +
      (∫ u in Ioi (0 : ℝ), channel H (1-H) H n u * channel H (1-H) H n (u+t)))
      (corr H t) := by
  simp_rw [channel_integral h₁ (show 0 < H by linarith) h₁.le,
    channel_integral h₁ (sub_pos.mpr h₁) (by linarith)]
  exact filtered_series h₀ h₁ ht

#print axioms response_integral
#print axioms channel_regression
#print axioms channel_reconstruction
end
end KiwiLean.P4a
