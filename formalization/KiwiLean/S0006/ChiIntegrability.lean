import KiwiLean.S0006.GaussianSchur
import Mathlib.MeasureTheory.Function.L2Space

/-! Integrability and exact second moments for the corrected reciprocal
radii. Chi-square is supported on positive reals. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

theorem chiSquared_integrable_inv {m : ℝ} (hm : 2<m) :
    Integrable (fun x : ℝ => x⁻¹) (chiSquaredLaw m) :=
  Integrable.of_integral_ne_zero ((chiSquared_inverse_moment hm).trans_ne (inv_ne_zero (by linarith)))

noncomputable def chiRadiusFactor (m x : ℝ) := Real.sqrt m / Real.sqrt x

lemma measurable_chiRadiusFactor (m : ℝ) : Measurable (chiRadiusFactor m) := by
  unfold chiRadiusFactor; fun_prop

theorem chiRadiusFactor_sq_eq {m : ℝ} (hm : 0≤m) :
    (fun x => (chiRadiusFactor m x)^2) =ᵐ[chiSquaredLaw m] (fun x => m*x⁻¹) := by
  filter_upwards [chiSquared_ae_positive m] with x hx
  change (Real.sqrt m / Real.sqrt x)^2 = m*x⁻¹
  rw [div_pow,Real.sq_sqrt hm,Real.sq_sqrt hx.le,div_eq_mul_inv]

theorem chiRadiusFactor_integrable_sq {m : ℝ} (hm : 2<m) :
    Integrable (fun x => (chiRadiusFactor m x)^2) (chiSquaredLaw m) :=
  ((chiSquared_integrable_inv hm).const_mul m).congr (chiRadiusFactor_sq_eq (by linarith : 0≤m)).symm

theorem chiRadiusFactor_second {m : ℝ} (hm : 2<m) :
    (∫ x, (chiRadiusFactor m x)^2 ∂chiSquaredLaw m) = m/(m-2) := by
  rw [integral_congr_ae (chiRadiusFactor_sq_eq (by linarith : 0≤m)),integral_const_mul,
    chiSquared_inverse_moment hm,div_eq_mul_inv]

theorem chiRadiusFactor_error_integrable_sq {m : ℝ} (hm : 2<m) :
    Integrable (fun x => (chiRadiusFactor m x-1)^2) (chiSquaredLaw m) := by
  let : IsProbabilityMeasure (chiSquaredLaw m) :=
    isProbabilityMeasure_gammaMeasure (by linarith : 0<m/2) (by norm_num)
  have HI := (chiRadiusFactor_integrable_sq hm).const_mul (2:ℝ)
  apply (HI.add (integrable_const 2)).mono' ((measurable_chiRadiusFactor m).sub measurable_const |>.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (chiRadiusFactor m x-1)^2≤2*(chiRadiusFactor m x)^2+2
  nlinarith [sq_nonneg (chiRadiusFactor m x+1)]

theorem integrable_of_measurable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω→ℝ} (hf : Measurable f) (h2 : Integrable (fun x=>f x^2) μ) :
    Integrable f μ :=
  ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h2).integrable (by norm_num)

end KiwiLean.S0006
#print axioms KiwiLean.S0006.chiRadiusFactor_second
