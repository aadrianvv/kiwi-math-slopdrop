import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! An actual C-infinity two-sided plateau with near-isometric slope. This
is the mean of an ordinary smooth transition over a window of width
1-δ. The derivative telescopes to the difference at the two *ends*,
so a bound on the derivative of the underlying smooth transition is not
needed. The radial obstacle test is thus exactly 1, not just close to it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real MeasureTheory Set
open scoped ContDiff Topology

theorem sharp_smooth_plateau {δ:ℝ} (dp:0<δ) (d1:δ<1):
    ∃χ:ℝ→ℝ, ContDiff ℝ ∞ χ ∧ (∀x, x≤0→χ x=0) ∧ (∀x,1≤x→χ x=1) ∧
       (∀x,0≤deriv χ x ∧ deriv χ x≤(1-δ)⁻¹) ∧
       Monotone χ ∧ ∀x,0≤χ x ∧ χ x≤1:=by
  let a:=1-δ
  have ap:0<a:=sub_pos.mpr d1
  let h:=fun t:ℝ=>smoothTransition (t/δ)
  have hc:ContDiff ℝ ∞ h:=smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  let F:=fun t:ℝ=>∫u in (0:ℝ)..t,h u
  have fd (t:ℝ):HasDerivAt F (h t) t:=intervalIntegral.integral_hasDerivAt_right
    (hc.continuous.intervalIntegrable ..) hc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuous.continuousAt
  have de:deriv F=h:=funext (fun t=>(fd t).deriv)
  have fs:ContDiff ℝ ∞ F:=contDiff_infty_iff_deriv.mpr ⟨fun t=>(fd t).differentiableAt,by rwa [de]⟩
  let χ:=fun t:ℝ=>(F t-F (t-a))/a
  have cs:ContDiff ℝ ∞ χ:=(fs.sub (fs.comp (contDiff_id.sub contDiff_const))).div_const a
  have win (t:ℝ):F t-F (t-a)=∫x in (t-a)..t,h x:=by
    have H:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hc.continuous.intervalIntegrable (0:ℝ) (t-a)) (hc.continuous.intervalIntegrable (t-a) t)
    dsimp only [F]
    linarith
  have left (t:ℝ) (ht:t≤0):χ t=0:=by
    have e:(∫x in (t-a)..t,h x)=∫_ in (t-a)..t,(0:ℝ):=by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (hx.2.le.trans ht) dp.le)
    dsimp only [χ];rw [win t,e,intervalIntegral.integral_zero,zero_div]
  have right (t:ℝ) (ht:1≤t):χ t=1:=by
    have e:(∫x in (t-a)..t,h x)=∫_ in (t-a)..t,(1:ℝ):=by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      exact smoothTransition.one_of_one_le ((one_le_div dp).mpr (by dsimp only [a] at hx;linarith [hx.1]))
    dsimp only [χ];rw [win t,e,intervalIntegral.integral_const,smul_eq_mul,mul_one,
      sub_sub_cancel,div_self ap.ne']
  have gradient (x:ℝ):deriv χ x=(h x-h (x-a))/a:=by
    have b:HasDerivAt (fun t:ℝ=>F (t-a)) (h (x-a)) x:=by
      simpa only [Function.comp_def,id_eq,mul_one] using (fd (x-a)).comp x ((hasDerivAt_id x).sub_const a)
    exact (((fd x).sub b).div_const a).deriv
  have cost (x:ℝ):0≤deriv χ x ∧ deriv χ x≤a⁻¹:=by
    rw [gradient]
    have m:h (x-a)≤h x:=smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) dp.le)
    refine ⟨div_nonneg (sub_nonneg.mpr m) ap.le,?_⟩
    rw [←one_div]
    exact div_le_div_of_nonneg_right (by dsimp only [h];linarith [smoothTransition.nonneg ((x-a)/δ),smoothTransition.le_one (x/δ)] : h x-h (x-a)≤1) ap.le
  have cm:Monotone χ:=monotone_of_deriv_nonneg (cs.differentiable (by norm_num)) (fun x=>(cost x).1)
  refine ⟨χ,cs,left,right,cost,cm,?_⟩
  intro x
  constructor
  · rcases le_total x 0 with k|k
    · exact (left x k).ge
    · exact (left 0 le_rfl).ge.trans (cm k)
  · rcases le_total 1 x with k|k
    · exact (right x k).le
    · exact (cm k).trans (right 1 le_rfl).le

#print axioms sharp_smooth_plateau
end KiwiLean.S0003

