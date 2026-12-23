import KiwiLean.S0006.ChiMoments
import KiwiLean.S0006.GaussianResidual
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Identification of the Gaussian square sum with the gamma( d/2, rate 1/2 )
measure. The proof compares positive real MGFs on a half-line and then uses
analytic uniqueness on a vertical half-plane. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal BigOperators Topology

private lemma eq_laws_of_mgf_halfline {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν)
    {c : ℝ} (hc : 0 < c) (h : ∀ t < c, mgf X μ t = mgf Y ν t)
    (hp : ∀ t < c, 0 < mgf X μ t) : μ.map X = ν.map Y := by
  let U := {z : ℂ | z.re < c}
  have hiX : Iio c ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (fun t ht => mgf_pos_iff.mp (hp t ht)) isOpen_Iio
  have hiY : Iio c ⊆ interior (integrableExpSet Y ν) :=
    interior_maximal (fun t ht => mgf_pos_iff.mp ((h t ht) ▸ hp t ht)) isOpen_Iio
  have hx : AnalyticOnNhd ℂ (complexMGF X μ) U :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hiX hz)
  have hy : AnalyticOnNhd ℂ (complexMGF Y ν) U :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hiY hz)
  have hre : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF X μ x = complexMGF Y ν x := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)] with x hx
    rw [complexMGF_ofReal,complexMGF_ofReal,h x hx]
  have hcx : ∃ᶠ (z : ℂ) in 𝓝[≠] 0, complexMGF X μ z = complexMGF Y ν z := by
    obtain ⟨xs,ht,he⟩ := frequently_iff_seq_forall.mp hre
    apply frequently_iff_seq_forall.mpr
    refine ⟨fun n => (xs n : ℂ),?_,he⟩
    rw [tendsto_nhdsWithin_iff] at ht ⊢
    constructor
    · simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ht.1
    · filter_upwards [ht.2] with n hn
      simpa using hn
  have H := hx.eqOn_of_preconnected_of_frequently_eq hy
    ((convex_Iio c).linear_preimage Complex.reLm).isPreconnected (z₀:=0) (by exact hc) hcx
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX,← complexMGF_mul_I hY]
  apply H
  simpa [U] using hc

private lemma gamma_exponential_moment {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) : mgf id (gammaMeasure a r) t = (r/(r-t))^a := by
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [mgf,gammaMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _]
  have hh : (fun x : ℝ => (gammaPDF a r x).toReal • exp (t*id x)) =ᵐ[volume]
      (Ioi (0:ℝ)).indicator (fun x : ℝ => (r^a / Gamma a) * (x^(a-1) * exp (-((r-t)*x)))) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · simp [Set.indicator,hn.not_gt,gammaPDF_of_neg hn]
    · have hnn : 0 ≤ r^a / Gamma a * x^(a-1) * exp (-(r*x)) := by positivity
      simp only [Set.indicator,Set.mem_Ioi,ite_eq_left hp,gammaPDF_of_nonneg hp.le,
        ENNReal.toReal_ofReal hnn,smul_eq_mul,id_eq]
      rw [mul_assoc (r^a / Gamma a * x^(a-1)),← Real.exp_add,show -(r*x)+t*x= -((r-t)*x) by ring]
      ring
  rw [integral_congr_ae hh,integral_indicator measurableSet_Ioi,integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha (sub_pos.mpr ht), one_div,Real.inv_rpow (sub_nonneg.mpr ht.le),
    Real.div_rpow hr.le (sub_nonneg.mpr ht.le)]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',(Real.rpow_pos_of_pos (sub_pos.mpr ht) a).ne']

private lemma gaussian_square_exp_moment {t : ℝ} (ht : t < 1/2) :
    (∫ x : ℝ, exp (t*x^2) ∂gaussianReal 0 1) = (Real.sqrt (1-2*t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • exp (t*x^2) =
      (Real.sqrt (2*Real.pi))⁻¹ * exp (-(1/2-t)*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
    rw [mul_assoc, ← exp_add]
    congr 2; ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian]
  have hn : 0 < 1-2*t := by linarith
  have hw : 0 < 1/2-t := by linarith
  have H : Real.sqrt (π/(1/2-t))*Real.sqrt (1-2*t) = Real.sqrt (2*π) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have hdiv := (eq_div_iff (Real.sqrt_pos.mpr hn).ne').mpr H
  rw [hdiv,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0<2*π)).ne',one_mul]

/-- The two standard representations of chi-square agree as measures, without
a distributional hypothesis: d independent Gaussian squares and the gamma density. -/
theorem gaussianSquareSum_eq_chiSquaredLaw {d : ℕ} (hd : 0 < d) :
    gaussianSquareSum d = chiSquaredLaw d := by
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let X := fun x : Fin d → ℝ => ∑ i, (x i)^2
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  let : IsProbabilityMeasure (chiSquaredLaw d) := isProbabilityMeasure_gammaMeasure (by linarith : 0 < (d:ℝ)/2) (by norm_num)
  have h1 (t : ℝ) (ht : t<1/2) : mgf X μ t = ((sqrt (1-2*t))⁻¹)^d := by
    unfold mgf X μ
    simp_rw [Finset.mul_sum,Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (μ:=fun _ : Fin d => gaussianReal 0 1)
      (fun (_ : Fin d) (x : ℝ) => exp (t*x^2))]
    simp [gaussian_square_exp_moment ht]
  have h2 (t : ℝ) (ht : t<1/2) : mgf id (chiSquaredLaw d) t = ((sqrt (1-2*t))⁻¹)^d := by
    rw [chiSquaredLaw,gamma_exponential_moment (by linarith) (by norm_num) ht]
    have hn : 0 < 1-2*t := by linarith
    have hh : (1/2:ℝ)/(1/2-t)=(1-2*t)⁻¹ := by field_simp
    rw [hh,Real.inv_rpow hn.le,inv_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,
      ← Real.rpow_mul hn.le,show (1/2:ℝ)*(d:ℝ)=(d:ℝ)/2 by ring]
  have H := eq_laws_of_mgf_halfline (X:=X) (Y:=id) (μ:=μ) (ν:=chiSquaredLaw d)
    ((show Measurable X from Finset.measurable_fun_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)).aemeasurable) aemeasurable_id (by norm_num : (0:ℝ)<1/2)
    (fun t ht => (h1 t ht).trans (h2 t ht).symm)
    (fun t ht => by
      rw [h1 t ht]
      exact pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))) d)
  simpa [X,μ,gaussianSquareSum] using H

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gaussianSquareSum_eq_chiSquaredLaw
