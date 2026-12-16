import KiwiLean.R400.UpperExtremal
import KiwiLean.R400.FixedMuArithmetic

/-!
# BE's harmonic-measure parameter in the checked upper extremal model

BE (8.3) says that the real slit parameter is J(cos πω), while
(7.3)/(7.5) define the disk parameter. This file checks the actual
algebra of that interface. It does not assert BE's identification
of ω with the domain's harmonic measure.
-/

set_option autoImplicit false

namespace KiwiLean.R400.FixedMuBEParameter

open UpperExtremal FixedMuArithmetic
noncomputable section

def slitParameter (omega : ℝ) : ℝ :=
  (Real.cos (Real.pi * omega) + (Real.cos (Real.pi * omega))⁻¹) / 2

theorem cos_between_zero_one {omega : ℝ} (pos : 0 < omega) (ltHalf : omega < 1 / 2) :
    0 < Real.cos (Real.pi * omega) ∧ Real.cos (Real.pi * omega) < 1 := by
  have betaPos := mul_pos Real.pi_pos pos
  have betaSmall : Real.pi * omega < Real.pi / 2 := by
    have b := mul_lt_mul_of_pos_left ltHalf Real.pi_pos
    linarith
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], betaSmall⟩, ?_⟩
  have halfPi_lt_pi : (Real.pi / 2) < Real.pi := by linarith [Real.pi_pos]
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
    (betaSmall.le.trans halfPi_lt_pi.le) betaPos

theorem slitParameter_gt_one {omega : ℝ} (pos : 0 < omega) (ltHalf : omega < 1/2) :
    1 < slitParameter omega := by
  let c := Real.cos (Real.pi * omega)
  have hc : 0 < c := (cos_between_zero_one pos ltHalf).1
  have hc1 : c < 1 := (cos_between_zero_one pos ltHalf).2
  have exactGap : slitParameter omega - 1 = (c - 1)^2 / (2*c) := by
    change (c+c⁻¹)/2 - 1 = _
    field_simp [hc.ne']
    ring
  have p : 0 < (c - 1)^2 / (2*c) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hc1.ne)) (by positivity)
  linarith

private theorem phase_at_slit {omega : ℝ} (pos : 0 < omega) (ltHalf : omega < 1/2) :
    coveringPhase (slitParameter omega) = Real.cos (Real.pi * omega) := by
  let c := Real.cos (Real.pi * omega)
  have hc : 0 < c := (cos_between_zero_one pos ltHalf).1
  have hc1 : c < 1 := (cos_between_zero_one pos ltHalf).2
  have sqLess : c^2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by positivity)]
  have invLarger : c ≤ c⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hc).mpr (by nlinarith)
  have rad : slitParameter omega ^ 2 - 1 = ((c⁻¹-c)/2)^2 := by
    change ((c+c⁻¹)/2)^2 - 1 = _
    field_simp [hc.ne']
    ring
  unfold coveringPhase
  rw [rad, Real.sqrt_sq (by linarith)]
  change (c+c⁻¹)/2 - (c⁻¹-c)/2 = c
  ring

private theorem tan_half_ratio {x : ℝ} (small : x ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)) :
    Real.sin (2*x) / (1 + Real.cos (2*x)) = Real.tan x := by
  have cx := Real.cos_pos_of_mem_Ioo small
  have bot : 1 + Real.cos (2*x) = 2 * Real.cos x ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  have pos : 0 < 2 * Real.cos x ^ 2 := by positivity
  rw [bot, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  apply (div_eq_div_iff pos.ne' cx.ne').mpr
  ring

/-- Exact BE (7.5)/(8.3) parameter formula from the slit parameter. -/
theorem coveringParameter_eq_tan (omega : ℝ) (pos : 0 < omega) (ltHalf : omega < 1/2) :
    coveringParameter (slitParameter omega) = Real.tan (Real.pi * (1 - 2*omega) / 4) := by
  let beta := Real.pi * omega
  let x := Real.pi * (1 - 2*omega) / 4
  have bp : 0 < beta := mul_pos Real.pi_pos pos
  have bsmall : beta < Real.pi/2 := by
    have h := mul_lt_mul_of_pos_left ltHalf Real.pi_pos
    unfold beta
    linarith
  have sn : 0 ≤ Real.sin beta :=
    Real.sin_nonneg_of_nonneg_of_le_pi bp.le (by linarith [Real.pi_pos])
  have root : Real.sqrt (1 - Real.cos beta ^ 2) = Real.sin beta := by
    rw [show (1 - Real.cos beta ^ 2) = Real.sin beta ^ 2 by linarith [Real.sin_sq_add_cos_sq beta],
      Real.sqrt_sq sn]
  have relation : 2 * x = Real.pi/2 - beta := by unfold x beta; ring
  have xsmall : x ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [bp,bsmall,relation,Real.pi_pos], by linarith [bp,relation,Real.pi_pos]⟩
  unfold coveringParameter
  rw [phase_at_slit pos ltHalf]
  change Real.cos beta / (1 + Real.sqrt (1 - Real.cos beta ^ 2)) = Real.tan x
  rw [root, ← tan_half_ratio xsmall, relation, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

theorem coveringParameter_lt_of_comparison (omega : ℝ) (pos : 0 < omega) (ltHalf : omega < 1/2)
    (comparison : centerValue ≤ 2 * omega) : coveringParameter (slitParameter omega) < 1/39 :=
  mu_lt_of_comparison ltHalf.le comparison (coveringParameter_eq_tan omega pos ltHalf)

end
end KiwiLean.R400.FixedMuBEParameter
