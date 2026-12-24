import KiwiLean.P5d.SmoothCentral
import KiwiLean.P5d.GaussianDensity

/-! Gaussian translation as an exact density tilt. Fubini is justified
before comparing any likelihood, even outside the central region. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
open scoped ENNReal
noncomputable section

structure Test {α : Type} [MeasurableSpace α] (B : ℝ) (f : α → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ a, 0 ≤ f a
  le : ∀ a, f a ≤ B

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {B : ℝ} {f : α → ℝ}

theorem Test.integrable (h : Test B f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable f μ := by
  apply (integrable_const B).mono' h.meas.aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]
  exact h.le x

theorem Test.comp (h : Test B f) {g : β → α} (hg : Measurable g) :
    Test B (fun x ↦ f (g x)) :=
  ⟨h.meas.comp hg,fun _ ↦ h.nonneg _,fun _ ↦ h.le _⟩

theorem Test.integral_le (h : Test B f) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ) ≤ B := by
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (h.integrable μ) (integrable_const B) h.le

theorem Test.average {F : α × β → ℝ} (h : Test B F)
    (ν : Measure β) [IsProbabilityMeasure ν] :
    Test B (fun x ↦ ∫ y, F (x,y) ∂ν) :=
  ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,
    fun _ ↦ integral_nonneg (fun _ ↦ h.nonneg _),
    fun x ↦ (h.comp (g := fun y ↦ (x,y)) (by fun_prop)).integral_le ν⟩

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}

theorem gaussian_integral (hs : S.PosDef) (f : VectorD d → ℝ) :
    (∫ z, f z ∂(stepLaw S : Measure (VectorD d))) =
      ∫ z, gaussianWeight S z * f z := by
  have he : (stepLaw S : Measure (VectorD d)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gaussianWeight S z)) := by
    refine Measure.ext fun s hm ↦ ?_
    rw [step_density hs hm,withDensity_apply _ hm]
  have hm : Measurable (gaussianWeight S) := by
    have hc : Continuous (fun z : VectorD d ↦ z ⬝ᵥ S⁻¹ *ᵥ z) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    unfold gaussianWeight
    fun_prop
  rw [he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by unfold gaussianWeight; positivity),smul_eq_mul]

theorem gaussian_translate (hs : S.PosDef) (x : VectorD d) (s : ℝ) (f : VectorD d → ℝ) :
    (∫ z, f (z+s • x) ∂(stepLaw S : Measure (VectorD d))) =
      ∫ z, exp (drift S⁻¹ s z x - tax S⁻¹ s x) * f z ∂(stepLaw S : Measure (VectorD d)) := by
  rw [gaussian_integral hs,gaussian_integral hs]
  refine Eq.trans (b := ∫ z, gaussianWeight S (z-s • x) * f z) ?_ ?_
  · simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := (volume : Measure (VectorD d)))
        (fun z ↦ gaussianWeight S (z-s • x) * f z) (s • x))
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have ht : (S⁻¹)ᵀ = S⁻¹ := isHermitian_iff_isSymm.mp hs.inv.isHermitian
  have hc : x ⬝ᵥ S⁻¹ *ᵥ z = z ⬝ᵥ S⁻¹ *ᵥ x := by
    simpa only [ht] using dotProduct_transpose_mulVec S⁻¹ x z
  have he : -(log S.det + (z-s • x) ⬝ᵥ S⁻¹ *ᵥ (z-s • x))/2 =
      -(log S.det + z ⬝ᵥ S⁻¹ *ᵥ z)/2 + (drift S⁻¹ s z x - tax S⁻¹ s x) := by
    simp only [drift,tax,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,hc]
    ring
  unfold gaussianWeight
  dsimp only
  rw [he,exp_add]
  ring

def shiftMean (μ G : ProbabilityMeasure (VectorD d)) (s : ℝ) (f : VectorD d → ℝ) :=
  ∫ x, ∫ z, f (z+s • x) ∂(G : Measure (VectorD d)) ∂(μ : Measure (VectorD d))

theorem tilt_average (hs : S.PosDef) (μ : ProbabilityMeasure (VectorD d)) (s : ℝ)
    {f : VectorD d → ℝ} (h : Test B f) :
    Integrable (fun z ↦ kernel μ (drift S⁻¹ s z) (tax S⁻¹ s) * f z)
      (stepLaw S : Measure (VectorD d)) ∧
    shiftMean μ (stepLaw S) s f =
      ∫ z, kernel μ (drift S⁻¹ s z) (tax S⁻¹ s) * f z ∂(stepLaw S : Measure (VectorD d)) := by
  let G := (stepLaw S : Measure (VectorD d))
  let p (x z : VectorD d) := exp (drift S⁻¹ s z x-tax S⁻¹ s x)
  let F (x z : VectorD d) := p x z * f z
  have hp (x : VectorD d) : Integrable (p x) G := by
    apply Integrable.of_integral_ne_zero
    have he := gaussian_translate hs x s (fun _ ↦ 1)
    simp only [mul_one,integral_const,probReal_univ,one_smul] at he
    exact he.symm.trans_ne one_ne_zero
  have hn (x z : VectorD d) : 0 ≤ F x z :=
    mul_nonneg (exp_pos _).le (h.nonneg z)
  have he (x : VectorD d) : (∫ z, ‖F x z‖ ∂G) = ∫ z, f (z+s • x) ∂G := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn x _)]
    exact (gaussian_translate hs x s f).symm
  have hF : Measurable (Function.uncurry F) := by
    have hm : Continuous (fun w : VectorD d × VectorD d ↦ w.2 ⬝ᵥ S⁻¹ *ᵥ w.1) :=
      continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_fst)
    have hc : Measurable (fun w : VectorD d × VectorD d ↦ p w.1 w.2) :=
      ((measurable_const.mul hm.measurable).sub
        ((tax_measurable S⁻¹ s).comp measurable_fst)).exp
    exact hc.mul (h.meas.comp measurable_snd)
  have hf : Test B (fun w : VectorD d × VectorD d ↦ f (w.2+s • w.1)) :=
    h.comp (by fun_prop)
  have hi : Integrable (Function.uncurry F) ((μ : Measure (VectorD d)).prod G) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun x ↦ ?_
      apply ((hp x).mul_const B).mono'
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      refine Eventually.of_forall fun z ↦ ?_
      change ‖F x z‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x z)]
      exact mul_le_mul_of_nonneg_left (h.le z) (exp_pos _).le
    · change Integrable (fun x ↦ ∫ z, ‖F x z‖ ∂G) _
      simp_rw [he]
      exact (hf.average G).integrable _
  have hx (z : VectorD d) : (∫ x, F x z ∂(μ : Measure (VectorD d))) =
      kernel μ (drift S⁻¹ s z) (tax S⁻¹ s) * f z := integral_mul_const _ _
  constructor
  · simp_rw [← hx]
    exact hi.integral_prod_right
  · simp_rw [← hx]
    rw [← integral_integral_swap hi]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ gaussian_translate hs x s f)

#print axioms gaussian_translate
#print axioms tilt_average
end
end KiwiLean.P5d.Smooth