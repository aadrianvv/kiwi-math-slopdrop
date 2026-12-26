import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The exact logarithmic centering of the continuum cover-time law.
The result is a scalar consequence of the large-root equation, independent
of the stochastic or manifold hypotheses needed to establish that equation. -/
namespace KiwiLean.S0003
open Filter Topology
noncomputable section

/-- If the large solution satisfies the exact centering equation, then it
has the asserted two logarithmic orders and constant term. -/
theorem centering_expansion (d c : ℝ) (hd : 0 < d) (b : ℝ → ℝ)
    (hlarge : ∀ᶠ L in atTop, 1 ≤ b L)
    (heq : ∀ᶠ L in atTop, b L - d * Real.log (b L) = d * L + c) :
    Tendsto (fun L => b L - (d * L + d * Real.log L + c + d * Real.log d))
      atTop (𝓝 0) := by
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hlarge, heq, eventually_ge_atTop ((K-c)/d)] with L hL he hK
    have hlog := Real.log_nonneg hL
    have hmul := mul_nonneg hd.le hlog
    have hk : K-c ≤ L*d := (div_le_iff₀ hd).mp hK
    linarith
  have hlog : Tendsto (fun L => Real.log (b L) / b L) atTop (𝓝 0) :=
    ((show Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hb)
  have hc : Tendsto (fun L => c / b L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hb
  have hratio : Tendsto (fun L => L / b L) atTop (𝓝 (1/d)) := by
    have ht := (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub (hlog.const_mul d)).sub hc).div_const d
    simp only [mul_zero, sub_zero] at ht
    apply ht.congr'
    filter_upwards [hlarge,heq] with L hL he
    have hbn : b L ≠ 0 := by linarith
    field_simp [hd.ne', hbn]
    linarith
  have hr : Tendsto (fun L => b L / L) atTop (𝓝 d) := by
    simpa [inv_div, hd.ne'] using hratio.inv₀ (one_div_ne_zero hd.ne')
  have hlr : Tendsto (fun L => Real.log (b L / L)) atTop (𝓝 (Real.log d)) :=
    (Real.continuousAt_log hd.ne').tendsto.comp hr
  have ht := (hlr.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.log d) atTop (𝓝 (Real.log d)))).const_mul d
  simp only [sub_self, mul_zero] at ht
  apply ht.congr'
  filter_upwards [hlarge,heq,eventually_gt_atTop (0 : ℝ)] with L hL he hLp
  rw [Real.log_div (by linarith : b L ≠ 0) hLp.ne']
  linarith

#print axioms centering_expansion
end
end KiwiLean.S0003
