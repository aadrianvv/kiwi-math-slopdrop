import KiwiLean.R033.SechScalarSplit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Gaussian translation of a bounded scalar observable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem gaussian_PDF_score (x h : ℝ) :
    HasDerivAt (fun m => gaussianPDFReal m 1 x) ((x-h) * gaussianPDFReal h 1 x) h := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
  have dt := (((((hasDerivAt_id' h).const_sub x).pow 2).neg.div_const (2:ℝ)).exp.const_mul
    (√(2 * π))⁻¹)
  convert dt using 1; norm_num [Pi.neg_apply,Pi.pow_apply]
  ring

theorem gaussian_PDF_score_bound (x h : ℝ) (hh : h ∈ Ioo (-1:ℝ) 1) :
    |(x-h)*gaussianPDFReal h 1 x| ≤
      ((√(2 * π))⁻¹ * exp (1/4)) * exp (-(1/8)*x^2) := by
  rw [abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal,
    NNReal.coe_one,mul_one,mul_one,mul_left_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : |x-h| ≤ exp ((x-h)^2/4) :=
    le_trans (by nlinarith [sq_nonneg (|x-h| - 2),sq_abs (x-h)]) (Real.add_one_le_exp _)
  apply le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  nlinarith [sq_nonneg (x-2*h),mul_nonneg (sub_nonneg.mpr hh.1.le) (sub_nonneg.mpr hh.2.le)]

theorem gaussian_translation_derivative {f : ℝ → ℝ} (mf : Measurable f)
    (fb : ∀ x, |f x| ≤ 1) :
    HasDerivAt (fun h => ∫ x, f (x+h) ∂gaussianReal 0 1)
      (∫ x, x*f x ∂gaussianReal 0 1) 0 := by
  let F := fun h x => gaussianPDFReal h 1 x * f x
  let D := fun h x => (x-h) * gaussianPDFReal h 1 x * f x
  let B := fun x => ((√(2 * π))⁻¹ * exp (1/4)) * exp (-(1/8)*x^2)
  have im : Integrable B :=
    (integrable_exp_neg_mul_sq (show (0:ℝ)<1/8 by norm_num)).const_mul _
  have fm : ∀ h, Measurable (F h) := fun h => (measurable_gaussianPDFReal _ _).mul mf
  have int : Integrable (F 0) := by
    refine (integrable_gaussianPDFReal 0 1).mono' (fm _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (fb _)
  have bd : ∀ᵐ x, ∀ h ∈ Ioo (-1:ℝ) 1, ‖D h x‖ ≤ B x := by
    refine ae_of_all _ fun x h hh => ?_
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (fb _)).trans (gaussian_PDF_score_bound _ _ hh)
  have dm : Measurable (D 0) := by unfold D; fun_prop
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall (fun h => (fm h).aestronglyMeasurable)) int
    dm.aestronglyMeasurable bd im (ae_of_all _ fun x h _ =>
      (gaussian_PDF_score x h).mul_const (f x))).2
  have e : (fun h => ∫ x, f (x+h) ∂gaussianReal 0 1) = fun h => ∫ x, F h x := by
    funext h
    rw [←integral_map (f := f) (φ := fun x : ℝ => x+h)
      (by fun_prop) mf.aestronglyMeasurable,gaussianReal_map_add_const,
      zero_add,integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  rw [e,integral_gaussianReal_eq_integral_smul one_ne_zero]
  convert der using 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [D,smul_eq_mul]
  ring

theorem gaussian_column_derivative {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω × ℝ → ℝ}
    (mH : Measurable H) (Hb : ∀ z, |H z| ≤ 1) :
    HasDerivAt (fun h => ∫ z, H (z.1,z.2+h) ∂P.prod (gaussianReal 0 1))
      (∫ z, z.2 * H z ∂P.prod (gaussianReal 0 1)) 0 := by
  let f := fun x => ∫ w, H (w,x) ∂P
  have mf : Measurable f := (mH.stronglyMeasurable.integral_prod_left' (μ := P)).measurable
  have fb : ∀ x, |f x| ≤ 1 := by
    intro x
    have hh : ∀ᵐ w ∂P, ‖H (w,x)‖ ≤ 1 :=
      ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact Hb _
    simpa [f] using norm_integral_le_of_norm_le_const hh
  have e : (fun h => ∫ z, H (z.1,z.2+h) ∂P.prod (gaussianReal 0 1)) =
      fun h => ∫ x, f (x+h) ∂gaussianReal 0 1 := by
    funext h
    apply integral_prod_symm
    refine (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact Hb _
  have hi : Integrable (fun z => z.2 * H z) (P.prod (gaussianReal 0 1)) := by
    refine (IsGaussian.integrable_fun_id.abs.comp_snd P).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Hb _)
  rw [e,integral_prod_symm _ hi]
  simp_rw [integral_const_mul]
  exact gaussian_translation_derivative mf fb

#print axioms gaussian_column_derivative
end KiwiLean.R033
