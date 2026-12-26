import KiwiLean.R406.StripShape

/-! The two possible polynomial right hand sides of the folded identity.
Away from zero logarithmic growth, their scaling limits are determined
only by their degree and their common value at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

structure Drive (A : ℂ → ℂ) (n : ℕ) : Prop where
  pos : 0 < n
  zero : A 0 = 1
  cont : ContinuousAt A 0
  leading : Tendsto (fun z => ‖A z / z^n‖) (cocompact ℂ) (𝓝 1)

lemma inv_small : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

lemma linear_drive : Drive (fun z : ℂ => 1-z) 1 := by
  refine ⟨one_pos,sub_zero _,by fun_prop,?_⟩
  have H := (inv_small.sub_const 1).norm
  rw [zero_sub,norm_neg,norm_one] at H
  apply H.congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)]
    with z hz
  rw [pow_one,sub_div,div_self (norm_pos_iff.mp hz),one_div]

lemma quadratic_drive (κ : ℂ) : Drive (fun z : ℂ => 1-κ*z+z^2) 2 := by
  refine ⟨by norm_num,by simp,by fun_prop,?_⟩
  have H := (((inv_small.pow 2).sub (inv_small.const_mul κ)).add_const 1).norm
  norm_num at H
  apply H.congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)]
    with z hz
  have nz := norm_pos_iff.mp hz
  apply congrArg norm
  field_simp

namespace Drive

variable {A : ℂ → ℂ} {n : ℕ} (D : Drive A n) {u : Filter ℝ}
  {F : ℝ → ℂ} {L : ℝ → ℝ} {s : ℝ}

lemma at_infty (big : Tendsto L u atTop) (nz : ∀ᶠ r in u, F r ≠ 0)
    (t : Tendsto (fun r => log ‖F r‖ / L r) u (𝓝 s)) (sp : 0 < s) :
    Tendsto F u (cocompact ℂ) := by
  rw [←Metric.cobounded_eq_cocompact,←tendsto_norm_atTop_iff_cobounded]
  have H := tendsto_exp_atTop.comp (t.pos_mul_atTop sp big)
  apply H.congr'
  filter_upwards [nz,big.eventually (eventually_gt_atTop 0)] with r nr rp
  change exp (_ / L r * L r) = _
  rw [div_mul_cancel₀ _ rp.ne',exp_log (norm_pos_iff.mpr nr)]

lemma at_zero (big : Tendsto L u atTop) (nz : ∀ᶠ r in u, F r ≠ 0)
    (t : Tendsto (fun r => log ‖F r‖ / L r) u (𝓝 s)) (sn : s < 0) :
    Tendsto F u (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have H := tendsto_exp_atBot.comp (t.neg_mul_atTop sn big)
  apply H.congr'
  filter_upwards [nz,big.eventually (eventually_gt_atTop 0)] with r nr rp
  change exp (_ / L r * L r) = _
  rw [div_mul_cancel₀ _ rp.ne',exp_log (norm_pos_iff.mpr nr)]

include D

lemma high (big : Tendsto L u atTop) (nz : ∀ᶠ r in u, F r ≠ 0)
    (t : Tendsto (fun r => log ‖F r‖ / L r) u (𝓝 s)) (sp : 0 < s) :
    Tendsto (fun r => log ‖A (F r)‖ / L r) u (𝓝 (n*s)) := by
  have H := D.leading.comp (at_infty big nz t sp)
  have K := ((H.log one_ne_zero).div_atTop big).add (t.const_mul (n:ℝ))
  rw [zero_add] at K
  apply K.congr'
  filter_upwards [nz,H.eventually (lt_mem_nhds one_pos)] with r nr ar
  change 0 < ‖A (F r) / F r ^ n‖ at ar
  have NA : A (F r) ≠ 0 := by intro e; simp [e] at ar
  change log ‖A (F r) / F r ^ n‖ / L r + _ = _
  rw [norm_div,log_div (norm_ne_zero_iff.mpr NA)
    (norm_ne_zero_iff.mpr (pow_ne_zero _ nr)),norm_pow,log_pow]
  ring

lemma growth (big : Tendsto L u atTop) (nz : ∀ᶠ r in u, F r ≠ 0)
    (t : Tendsto (fun r => log ‖F r‖ / L r) u (𝓝 s)) (sn : s ≠ 0) :
    Tendsto (fun r => log ‖A (F r)‖ / L r) u (𝓝 (n*max s 0)) := by
  rcases lt_or_gt_of_ne sn with h|h
  · rw [max_eq_right h.le,mul_zero]
    have K := D.cont.tendsto.comp (at_zero big nz t h)
    rw [D.zero] at K
    exact (K.norm.log (norm_ne_zero_iff.mpr one_ne_zero)).div_atTop big
  rw [max_eq_left h.le]
  exact D.high big nz t h

end Drive
end Scaling
end KiwiLean.R406
