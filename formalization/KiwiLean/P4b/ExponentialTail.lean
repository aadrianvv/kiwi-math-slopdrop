import KiwiLean.P4b.TailBounds

/-! Uniform covariance bounds, including the parameter and dilation
derivatives, on compact Hurst-index intervals. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

variable {h t m : ℝ}

set_option maxHeartbeats 600000 in
theorem variation_bound (hh : 0 < h) (hh' : h < 1) (hm : m ≤ h) (hm' : m ≤ 1-h)
    (ht : 0 < t) : |variation h t| ≤ 50*(1+t)*mode (-m) t := by
  obtain ⟨hl,hu⟩ := R_estimate hh hh' hm hm' ht
  have hr := (half_pos (mode_pos _ _)).le.trans hl
  obtain ⟨⟨hs,hs'⟩,hp,hp'⟩ := tail_terms (p := 2+2*h) (by linarith) (by linarith) ht hm'
  have he := mode_pos (-m) t
  have h₀ := mode_pos (-h) t
  have h₁ := mode_pos (-(1+h)) t
  have ha := mode_bound ht.le hm
  have hb := mode_bound ht.le (show m ≤ 1+h by linarith)
  have hc := mul_le_mul (show 2+2*h ≤ 4 by linarith) ha h₀.le (by norm_num)
  have hd := mul_le_mul_of_nonneg_right (show 2 ≤ 2+4*h by linarith)
    (show 0 ≤ 50*(1+t)*mode (-m) t by positivity)
  have hv := variation_identity hh ht
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2+4*h by positivity)
    linarith only [hv, hd, he, mul_pos ht he, h₀, mul_pos ht h₁, hu, hp,
      mul_nonneg ht.le hs, mul_le_mul_of_nonneg_left hc ht.le]
  apply le_of_mul_le_mul_left _ (show 0 < 2+4*h by positivity)
  linarith only [hv, hd, he, mul_pos ht he, ha, hr, hp', mul_le_mul_of_nonneg_left hb ht.le,
    mul_le_mul_of_nonneg_left hs' ht.le,
    mul_pos (show 0 < (2+2*h)*t by positivity) h₀]

theorem mode_absorb (hm : 0 < m) (ht : 0 ≤ t) :
    (1+t)*mode (-m) t ≤ (1+2/m)*mode (-(m/2)) t := by
  have ha : 1+t ≤ (1+2/m)*mode (m/2) t := by
    have hh := Real.add_one_le_exp (m/2*t)
    unfold mode
    rw [add_mul, one_mul]
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2/m by positivity)
    rw [mul_add, show 2/m*(m/2*t) = t by field_simp] at he
    linarith [Real.one_le_exp (show 0 ≤ m/2*t by positivity), show 0 < 2/m by positivity]
  refine (mul_le_mul_of_nonneg_right ha (mode_pos (-m) t).le).trans_eq ?_
  rw [mul_assoc, ← mode_sum, show m/2 + -m = -(m/2) by ring]

/-- Equation (3), with a uniform explicit constant for all positive lags. -/
theorem exponential_tail (hm : 0 < m) (hh : m ≤ h) (hh' : m ≤ 1-h) (ht : 0 < t) :
    |R h t| + |deriv (fun s ↦ R s t) h| + t * |deriv (R h) t| ≤
      80*(1+2/m)*exp (-(m/2)*t) := by
  have ha := hm.trans_le hh
  have hb : h < 1 := by linarith
  obtain ⟨hl,hu⟩ := R_estimate ha hb hh hh' ht
  rw [abs_of_pos ((half_pos (mode_pos _ _)).trans_le hl), (dR ha ht).deriv]
  change R h t + |variation h t| + t * |speed h t| ≤ 80*(1+2/m)*mode (-(m/2)) t
  have hs := mul_le_mul_of_nonneg_left (speed_bound ha hb hh hh' ht) ht.le
  linarith only [hu, hs, variation_bound ha hb hh hh' ht, mode_absorb hm ht.le,
    mode_pos (-m) t, mul_pos ht (mode_pos (-m) t)]

#print axioms variation_bound
#print axioms exponential_tail
end
end KiwiLean.P4b
