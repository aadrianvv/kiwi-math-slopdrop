import KiwiLean.S0003.PoincareVarianceRead
import KiwiLean.S0003.PoincareBallPair
/-! Genuine local L² Poincaré at the Lebesgue mean on a coordinate
ball. The volume is arbitrary nonzero additive Haar measure; the
energy constant does not depend on its normalization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem actual_ball_poincare (μ:Measure H) [μ.IsAddHaarMeasure] (a:H) {R:ℝ} (rp:0<R)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D):
    (∫x in closedBall a R,(F x-(∫z in closedBall a R,F z ∂μ)/μ.real (closedBall a R))^2 ∂μ)≤
      4*(R^2*2^Module.finrank ℝ H)*(∫p in closedBall a R,‖D p‖^2 ∂μ) :=by
  let C:=closedBall a R
  let ν:=μ.restrict C
  have cmp:IsCompact C:=isCompact_closedBall _ _
  have : IsFiniteMeasure ν:=isFiniteMeasure_restrict.2 cmp.measure_lt_top.ne
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have i:Integrable F ν:=fc.continuousOn.integrableOn_compact cmp
  have f2:Continuous (fun x=>(F x)^2):=by fun_prop
  have i2:Integrable (fun x=>(F x)^2) ν:=f2.continuousOn.integrableOn_compact cmp
  have p:0<μ.real C:=ENNReal.toReal_pos (Metric.measure_closedBall_pos μ a rp).ne' cmp.measure_lt_top.ne
  have νC:ν.real univ=μ.real C:=measureReal_restrict_apply_univ _
  have pc:0<ν.real univ:=by rw [νC];exact p
  let m:=(∫z,F z ∂ν)/ν.real univ
  let V:=∫x,(F x-m)^2 ∂ν
  let h:=fun z:H×H=>(F z.2-F z.1)^2
  have hc:Continuous h:=by unfold h;fun_prop
  have hp:Integrable h (ν.prod ν):=by
    change Integrable h ((μ.restrict C).prod (μ.restrict C))
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (cmp.prod cmp)
  have low:=integral_mono (integrable_const V) hp.integral_prod_left
    (fun y=>actual_mean_minimizes ν F i i2 pc (F y))
  rw [integral_const,smul_eq_mul,νC] at low
  have bound:=ball_pair_poincare μ a rp.le F D hd dc
  have z:=le_of_mul_le_mul_left (low.trans bound) p
  change (∫x,(F x-(∫z,F z ∂ν)/μ.real C)^2 ∂ν)≤_
  rw [←νC]
  exact z

#print axioms actual_ball_poincare
end KiwiLean.S0003
