import KiwiLean.R411.FractionalTest
import Mathlib.Analysis.Fourier.Inversion

/-! # The Fourier multiplier of the fractional test

The substitution `y = t²` reduces the integral of the derivative of
`√y` against a complex exponential to the complex Gaussian integral.
An integration by parts supplies the additional inverse power.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter
open scoped Topology FourierTransform

private theorem cexp_rpow_integrable {a : ℂ} (ha : 0 < a.re)
    {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun y : ℝ => ((y ^ s : ℝ) : ℂ) * Complex.exp (-a*y)) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow hs (by norm_num : (0 : ℝ) < 1) ha
  refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hy) _),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re, Real.rpow_one]

private theorem half_power_split {a : ℂ} (ha : 0 < a.re) :
    ((π : ℂ)/a)^(1/2 : ℂ) = (√π : ℂ) * (a ^ (1/2 : ℂ))⁻¹ := by
  have h : a ≠ 0 := by intro he; simp [he] at ha
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : a.arg ≠ π := Complex.slitPlane_arg_ne_pi (Or.inl ha)
  rw [← Complex.inv_cpow _ _ he, Real.sqrt_eq_rpow, Complex.ofReal_cpow pi_pos.le]
  push_cast
  rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero hpi (inv_ne_zero h)),
    Complex.log_ofReal_mul Real.pi_pos (inv_ne_zero h), add_mul, Complex.exp_add,
    Complex.cpow_def_of_ne_zero hpi, Complex.cpow_def_of_ne_zero (inv_ne_zero h),
    Complex.ofReal_log Real.pi_pos.le]

private theorem half_power_integral {a : ℂ} (ha : 0 < a.re) :
    (∫ y in Ioi (0 : ℝ), (√y : ℂ) * Complex.exp (-a*y)) =
      (√π : ℂ) / 2 * a ^ (-(3/2) : ℂ) := by
  let u := fun y : ℝ => (√y : ℂ)
  let d := fun y : ℝ => ((1 / (2 * √y) : ℝ) : ℂ)
  let v := fun y : ℝ => Complex.exp (-a*y)
  have hu (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt u (d y) y :=
    (Real.hasDerivAt_sqrt (ne_of_gt hy)).ofReal_comp
  have hv (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) : HasDerivAt v (-a * v y) y := by
    simpa [v, mul_comm] using ((hasDerivAt_id' y).ofReal_comp.const_mul (-a)).cexp
  have hu' : IntegrableOn (u * (fun y => -a * v y)) (Ioi 0) := by
    have hi := (cexp_rpow_integrable ha (by norm_num : (-1 : ℝ) < 1/2)).const_mul (-a)
    simpa only [u, v, Real.sqrt_eq_rpow, Pi.mul_def, mul_left_comm (-a)] using! hi
  have hv' : IntegrableOn (d * v) (Ioi 0) := by
    apply ((cexp_rpow_integrable ha (by norm_num : (-1 : ℝ) < -(1/2))).const_mul
      (1/2 : ℂ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [Pi.mul_apply, d, v, Real.rpow_neg (le_of_lt hy), ← Real.sqrt_eq_rpow]
    push_cast
    ring
  have hz : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (u * v) := by unfold u v; fun_prop
    simpa [u] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have ht : Tendsto (u * v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) a.re ha).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp [u, v, Complex.norm_exp, Real.sqrt_eq_rpow]
    rw [abs_of_nonneg (by positivity)]
  have hG : (∫ y in Ioi (0 : ℝ), d y * v y) = ((π : ℂ)/a)^(1/2 : ℂ) / 2 := by
    rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0 : ℝ) < 2),
      ← integral_gaussian_complex_Ioi ha]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    simp only [d, v, Real.rpow_two, Real.sqrt_sq hx'.le, Complex.real_smul,
      show (2-1 : ℝ) = 1 by norm_num, Real.rpow_one]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hx'.ne']
  have he := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hu' hv' hz ht
  simp_rw [mul_left_comm (u _) (-a), integral_const_mul, hG, half_power_split ha] at he
  have h : a ≠ 0 := by intro h; simp [h] at ha
  rw [Complex.cpow_neg, show (3/2 : ℂ) = 1+1/2 by norm_num, Complex.cpow_add _ _ h,
    Complex.cpow_one]
  change (∫ y in Ioi (0 : ℝ), u y * v y) = _
  apply mul_left_cancel₀ (neg_ne_zero.mpr h)
  rw [he, mul_inv_rev]
  field_simp
  ring

theorem fractionalWeight_nonpos {y : ℝ} (z : ℝ) (hy : y ≤ 0) : fractionalWeight z y = 0 := by
  simp [fractionalWeight, Real.sqrt_eq_zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hy Real.pi_pos.le)]

theorem fractionalWeight_integrable {z : ℝ} (hz : 0 < z) :
    Integrable (fun y => (fractionalWeight z y : ℂ)) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioi (0 : ℝ)) ?_
    (fun y hy => by rw [fractionalWeight_nonpos z (le_of_not_gt hy), Complex.ofReal_zero])
  have hi := cexp_rpow_integrable (a := z) (by rwa [ofReal_re])
    (by norm_num : (-1 : ℝ) < 1/2)
  apply (hi.const_mul ((2 : ℂ) / (√π : ℂ))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [fractionalWeight, Real.sqrt_div (le_of_lt hy), ← Real.sqrt_eq_rpow]
  push_cast
  ring

/-- Frequency convention of §5, using `exp(i v y)`. -/
noncomputable def fractionalMultiplier (z v : ℝ) : ℂ :=
  ((z : ℂ) - I * v) ^ (-(3/2) : ℂ)

theorem fractionalMultiplier_integral {z : ℝ} (hz : 0 < z) (v : ℝ) :
    (∫ y : ℝ, Complex.exp (I * v * y) * (fractionalWeight z y : ℂ)) =
      fractionalMultiplier z v := by
  let a := (z : ℂ) - I*v
  have ha : 0 < a.re := by simpa [a] using hz
  have he (y : ℝ) (hy : 0 < y) : Complex.exp (I*v*y) * (fractionalWeight z y : ℂ) =
      (2 : ℂ) / (√π : ℂ) * ((√y : ℂ) * Complex.exp (-a*y)) := by
    rw [fractionalWeight, Real.sqrt_div hy.le]
    push_cast
    rw [show -a*y = I*v*y + -z*y by unfold a; ring, Complex.exp_add]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (fun y hy => by rw [fractionalWeight_nonpos z (le_of_not_gt hy), ofReal_zero, mul_zero])]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, half_power_integral ha]
  unfold fractionalMultiplier
  change _ = a ^ (-(3/2) : ℂ)
  have hp : (√π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp

theorem fractionalWeight_fourier {z : ℝ} (hz : 0 < z) (v : ℝ) :
    𝓕 (fun y => (fractionalWeight z y : ℂ)) v = fractionalMultiplier z (-2*π*v) := by
  rw [Real.fourier_eq', ← fractionalMultiplier_integral hz]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, Real.inner_apply]
  push_cast
  congr 2
  ring

#print axioms fractionalWeight_fourier

end KiwiLean.R411
