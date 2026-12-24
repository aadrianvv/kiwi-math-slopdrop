import KiwiLean.S0006.VariableGauge
import Mathlib.Probability.Distributions.Gamma

/-! Reciprocal chi radius error, stated directly for the underlying chi-square
(gamma) law. No appeal to a formalized Wishart law or any asymptotic assumption. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

theorem gamma_real_power_moment {a r p : ℝ} (ha : 0 < a) (hr : 0 < r) (hap : 0 < a+p) :
    (∫ x, x^p ∂gammaMeasure a r) = Gamma (a+p) / (r^p * Gamma a) := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _]
  have hfun : (fun x : ℝ => (gammaPDF a r x).toReal • x^p) =ᵐ[volume]
      (Ioi (0:ℝ)).indicator (fun x : ℝ => (r^a / Gamma a) * (x^(a+p-1) * exp (-(r*x)))) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · simp [Set.indicator,hn.not_gt,gammaPDF_of_neg hn]
    · have hnn : 0 ≤ r^a / Gamma a * x^(a-1) * exp (-(r*x)) := by positivity
      simp only [Set.indicator, Set.mem_Ioi,ite_eq_left hp, gammaPDF_of_nonneg hp.le,
        ENNReal.toReal_ofReal hnn,smul_eq_mul]
      rw [show a+p-1=(a-1)+p by ring,Real.rpow_add hp]
      ring
  rw [integral_congr_ae hfun,integral_indicator measurableSet_Ioi,integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hap hr,one_div,Real.inv_rpow hr.le,Real.rpow_add hr]
  field_simp [Real.rpow_pos_of_pos hr a |>.ne',Real.rpow_pos_of_pos hr p |>.ne',(Real.Gamma_pos_of_pos ha).ne']

noncomputable def chiSquaredLaw (m : ℝ) : Measure ℝ := gammaMeasure (m/2) (1/2)

theorem chiSquared_first_moment {m : ℝ} (hm : 0 < m) :
    (∫ x, x ∂chiSquaredLaw m) = m := by
  have H := gamma_real_power_moment (a:=m/2) (r:=1/2) (p:=1) (by linarith) (by norm_num) (by linarith)
  simp only [Real.rpow_one,Real.Gamma_add_one (by linarith : m/2 ≠ 0)] at H
  rw [chiSquaredLaw,H]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < m/2)).ne']

theorem chiSquared_inverse_moment {m : ℝ} (hm : 2 < m) :
    (∫ x : ℝ, x⁻¹ ∂chiSquaredLaw m) = (m-2)⁻¹ := by
  have H := gamma_real_power_moment (a:=m/2) (r:=1/2) (p:= -1) (by linarith) (by norm_num) (by linarith)
  simp only [Real.rpow_neg_one] at H
  have ha : 0 < m/2-1 := by linarith
  have hrec : Gamma (m/2) = (m/2-1)*Gamma (m/2-1) := by
    convert Real.Gamma_add_one ha.ne' using 1; ring_nf
  rw [chiSquaredLaw,H,hrec,show m/2 + -1 = m/2-1 by ring]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',ha.ne',show m-2 ≠ 0 by linarith]

lemma reciprocal_radius_error_pointwise {m D : ℝ} (hm : 0 < m) (hD : 0 < D) :
    (Real.sqrt m / D - 1)^2 ≤ (m-D^2)^2/(m*D^2) := by
  have h : Real.sqrt m ^2=m := Real.sq_sqrt hm.le
  have hh : (Real.sqrt m / D - 1)^2*(m*D^2)=(Real.sqrt m-D)^2*m := by field_simp
  rw [le_div_iff₀ (by positivity),hh]
  calc
    _ ≤ (Real.sqrt m-D)^2*(Real.sqrt m+D)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [mul_nonneg (Real.sqrt_nonneg m) hD.le,sq_nonneg D]
    _ = _ := by rw [← mul_pow,show (Real.sqrt m-D)*(Real.sqrt m+D) = m-D^2 by nlinarith]

/-- The O(1/m) estimate for the reciprocal radius required by equation (4),
under the actual chi-square probability distribution (every real m>2). -/
theorem reciprocal_chi_error_bound {m : ℝ} (hm : 2 < m) :
    (∫ x : ℝ, (Real.sqrt m / Real.sqrt x - 1)^2 ∂chiSquaredLaw m) ≤ 2/(m-2) := by
  have hm0 : 0 < m := by linarith
  let μ := chiSquaredLaw m
  let : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by linarith : 0 < m/2) (by norm_num)
  have he : (∫ x : ℝ, x ∂μ) = m := chiSquared_first_moment hm0
  have hi : (∫ x : ℝ, x⁻¹ ∂μ) = (m-2)⁻¹ := chiSquared_inverse_moment hm
  have hx : Integrable (fun x : ℝ => x) μ := Integrable.of_integral_ne_zero (he.trans_ne hm0.ne')
  have hxinv : Integrable (fun x : ℝ => x⁻¹) μ := Integrable.of_integral_ne_zero
    (hi.trans_ne (inv_ne_zero (by linarith)))
  have hpos : ∀ᵐ x ∂μ, 0 < x := by
    apply (ae_withDensity_iff ((measurable_gammaPDFReal _ _).ennreal_ofReal)).mpr
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx hd
    by_contra! h
    exact hd (gammaPDF_of_neg (lt_of_le_of_ne h hx))
  have bnd : ∀ᵐ x ∂μ, (Real.sqrt m / Real.sqrt x -1)^2 ≤ m*x⁻¹ - 2 + x/m := by
    filter_upwards [hpos] with x h
    have H := reciprocal_radius_error_pointwise hm0 (Real.sqrt_pos.mpr h)
    rw [Real.sq_sqrt h.le] at H
    calc _ ≤ _ := H
         _ = _ := by field_simp; ring
  have hu := ((hxinv.const_mul m).sub (integrable_const 2)).add (hx.div_const m)
  calc
    _ ≤ ∫ x : ℝ, m*x⁻¹ - 2 + x/m ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hu bnd
    _ = _ := by
      rw [integral_add (f:=fun x : ℝ => m*x⁻¹-2) (g:=fun x : ℝ => x/m) ((hxinv.const_mul m).sub (integrable_const 2)) (hx.div_const m),
        integral_sub (f:=fun x : ℝ => m*x⁻¹) (g:=fun _ => (2:ℝ)) (hxinv.const_mul m) (integrable_const 2),integral_const,probReal_univ,
        one_smul,integral_const_mul,integral_div,hi,he]
      field_simp [show m-2≠0 by linarith]
      ring

end KiwiLean.S0006
#print axioms KiwiLean.S0006.reciprocal_chi_error_bound
