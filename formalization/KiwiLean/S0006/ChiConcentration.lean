import KiwiLean.S0006.ChiMoments
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic

/-! Explicit chi-square relative concentration for the diverging-codimension
branch of the section crossover, from the actual gamma probability law. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology

theorem chiSquared_second_moment {m : ℝ} (hm : 0 < m) :
    (∫ x : ℝ, x^2 ∂chiSquaredLaw m) = m*(m+2) := by
  let a := m/2
  have ha : 0<a := by dsimp [a]; linarith
  have H := gamma_real_power_moment (a:=a) (r:=1/2) (p:=2) ha (by norm_num) (by linarith)
  simp only [Real.rpow_two] at H
  have hrec : Gamma (a+2) = (a+1)*a*Gamma a := by
    rw [show a+2 = (a+1)+1 by ring,Real.Gamma_add_one (by linarith : a+1≠0),
      Real.Gamma_add_one ha.ne']; ring
  change (∫ x : ℝ, x^2 ∂gammaMeasure a (1/2)) = _
  rw [H,hrec]
  field_simp [(Real.Gamma_pos_of_pos ha).ne']
  dsimp [a]
  ring

theorem chiSquared_relative_tail {m ε : ℝ} (hm : 0<m) (hε : 0<ε) :
    chiSquaredLaw m {x : ℝ | ε ≤ |x/m - 1|} ≤ ENNReal.ofReal ((2/ε^2)/m) := by
  let μ := chiSquaredLaw m
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by linarith : 0<m/2) (by norm_num)
  have he : (∫ x : ℝ, x ∂μ)=m := chiSquared_first_moment hm
  have he2 : (∫ x : ℝ, x^2 ∂μ)=m*(m+2) := chiSquared_second_moment hm
  have hL : MemLp (id : ℝ → ℝ) 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).2
    (Integrable.of_integral_ne_zero (he2.trans_ne (by positivity)))
  have hv : variance id μ = 2*m := by
    rw [variance_eq_sub hL]
    change (∫ x : ℝ, x^2 ∂μ) - (∫ x : ℝ, x ∂μ)^2 = _
    rw [he2,he]; ring
  have H := meas_ge_le_variance_div_sq hL (mul_pos hε hm)
  change μ {x | ε*m ≤ |x - ∫ x : ℝ, x ∂μ|} ≤ _ at H
  rw [he,hv] at H
  have heq : {x : ℝ | ε ≤ |x/m - 1|} = {x : ℝ | ε*m ≤ |x-m|} := by
    ext x; change ε≤|x/m-1| ↔ ε*m≤|x-m|
    rw [show x/m-1=(x-m)/m by field_simp,abs_div,abs_of_pos hm,le_div_iff₀ hm]
  rw [heq]
  convert H using 2
  field_simp

theorem chiSquared_relative_lln (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => chiSquaredLaw n {x : ℝ | ε ≤ |x/(n:ℝ)-1|}) atTop (𝓝 0) := by
  have hR := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (2/ε^2 : ℝ))
  have hR' : Tendsto (fun n : ℕ => ENNReal.ofReal ((2/ε^2)/(n:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR'
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact chiSquared_relative_tail (by exact_mod_cast hn) hε

end KiwiLean.S0006
#print axioms KiwiLean.S0006.chiSquared_relative_lln
