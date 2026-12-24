import KiwiLean.P4a.ChannelPairing

/-! Exact time-shifted inner products for ordinary and residual channels.
Rows are future coordinates; columns are initial coordinates. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

variable {a l : ℝ}

theorem shift_fast_fast (hl : 0 < l) (t : ℝ) :
    Pairing (fun u ↦ impulse l (u+t)) (impulse l) (exp (-l*t)) := by
  simp_rw [impulse_shift]
  simpa only [mul_one] using (impulse_pair hl).scale (exp (-l*t))

theorem shift_fast_slow (ha : 0 < a) (hl : a < l) (b t c : ℝ) :
    Pairing (fun u ↦ impulse l (u+t)) (fun u ↦ c * residualPulse a l b u) 0 := by
  simp_rw [impulse_shift]
  simpa only [mul_zero] using (((residual_fast ha hl b).scale c).symm.scale (exp (-l*t)))

theorem shift_slow_fast (ha : 0 < a) (hl : a < l) (b t c : ℝ) :
    Pairing (fun u ↦ c * residualPulse a l b (u+t)) (impulse l) (c * rowCoeff a l b t) := by
  simp_rw [residualPulse_shift ha hl]
  simpa only [mul_zero,mul_one,zero_add] using
    ((residual_fast ha hl b).lin (impulse_pair (ha.trans hl)) (exp (-a*t))
      (rowCoeff a l b t)).scale c

theorem shift_slow_slow (ha : 0 < a) (hl : a < l) (b t c : ℝ) :
    Pairing (fun u ↦ c * residualPulse a l b (u+t)) (fun u ↦ c * residualPulse a l b u)
      (c * (c * (exp (-a*t) * pulseVar a l b))) := by
  simp_rw [residualPulse_shift ha hl]
  simpa only [mul_zero,add_zero] using
    ((((residual_pair ha hl b).lin (residual_fast ha hl b).symm (exp (-a*t))
      (rowCoeff a l b t)).scale c).symm.scale c).symm

variable {H w : ℝ}

theorem pulseVar_sum (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) :
    HasSum (fun n ↦ pulseVar a (rate H n) (amplitude H a w n)) (residualVar H a w) :=
  (modeVar_sum h₀ h₁ ha ha' hw).summable.hasSum.sub (regression_ell2 h₀ h₁ ha ha' hw).hasSum

theorem scaled_pulse_sum (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (t : ℝ) :
    HasSum (fun n ↦ (√(residualVar H a w))⁻¹ * ((√(residualVar H a w))⁻¹ *
      (exp (-a*t) * pulseVar a (rate H n) (amplitude H a w n)))) (exp (-a*t)) := by
  have hp : 0 < residualVar H a w := residual_positive h₀ h₁ ha ha' hw
  have he : (√(residualVar H a w))⁻¹ * ((√(residualVar H a w))⁻¹ *
      (exp (-a*t) * residualVar H a w)) = exp (-a*t) := by
    rw [← mul_assoc,← sq,inv_pow,sq_sqrt hp.le]
    field_simp
  have hh := (((pulseVar_sum h₀ h₁ ha ha' hw).mul_left (exp (-a*t))).mul_left
    (√(residualVar H a w))⁻¹).mul_left (√(residualVar H a w))⁻¹
  rw [he] at hh
  exact hh

#print axioms shift_fast_slow
#print axioms shift_slow_fast
#print axioms shift_slow_slow
#print axioms scaled_pulse_sum
end
end KiwiLean.P4a
