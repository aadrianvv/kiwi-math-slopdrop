import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
/-! Product lift of the uniform packet moment estimate, needed for
randomized couplings of an observed Gaussian packet to spatial increments.
A Borel function of the packet and an independent uniform seed can implement
any particular local coupling. No independence of observations after
conditioning on global survival is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem integral_square_prob {Y:Type*} [MeasurableSpace Y] (ρ:Measure Y)
    [IsProbabilityMeasure ρ] {g:Y→ℝ≥0∞} (mg:Measurable g) :
    (∫⁻y,g y ∂ρ)^(2:ℝ)≤∫⁻y,g y^(2:ℝ) ∂ρ := by
  have hc:(2:ℝ).HolderConjugate 2:=by rw [Real.holderConjugate_iff];norm_num
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hc mg.aemeasurable
    (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  have J:(∫⁻y,g y ∂ρ)≤(∫⁻y,g y^(2:ℝ) ∂ρ)^(1/(2:ℝ)):=by
    simpa only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ] using H
  have M:=ENNReal.rpow_le_rpow J (by norm_num:0≤(2:ℝ))
  rwa [←ENNReal.rpow_mul,show (1/(2:ℝ))*2=1 by norm_num,ENNReal.rpow_one] at M

theorem local_moment_auxiliary {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν:Measure X} {ρ:Measure Y} [IsProbabilityMeasure ρ] {K:ℝ≥0∞}
    (bound:∀(g:X→ℝ≥0∞),Measurable g→(∫⁻x,g x ∂ν)≤K*(∫⁻x,g x^(2:ℝ) ∂μ)^(1/(2:ℝ)))
    (f:X×Y→ℝ≥0∞) (mf:Measurable f):
    (∫⁻z,f z ∂ν.prod ρ)≤K*(∫⁻z,f z^(2:ℝ) ∂μ.prod ρ)^(1/(2:ℝ)) := by
  let g:=fun x=>∫⁻y,f (x,y) ∂ρ
  have mg:Measurable g:=mf.lintegral_prod_right'
  calc
    _ = ∫⁻x,g x ∂ν :=lintegral_prod _ mf.aemeasurable
    _ ≤ _ :=bound g mg
    _ ≤ K*(∫⁻z,f z^(2:ℝ) ∂μ.prod ρ)^(1/(2:ℝ)) := by
      apply mul_le_mul le_rfl _ (zero_le _) (zero_le _)
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [lintegral_prod _ (mf.pow_const (2:ℝ)).aemeasurable]
      exact lintegral_mono fun x=>integral_square_prob ρ (mf.comp measurable_prodMk_left)
#print axioms local_moment_auxiliary
end KiwiLean.R007.Gaussian
