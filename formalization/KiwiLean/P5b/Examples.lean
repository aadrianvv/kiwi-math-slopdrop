import KiwiLean.P5b.Comparison
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! All scales of the three centered continuous laws in the numerical
prediction. The moment assumptions are proved from the displayed laws. -/
namespace KiwiLean.P5b
open KiwiLean.P5a MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem comparison_of_law (h : IID X μ) {ν : Measure ℝ}
    (hl : μ.map (X 0) = ν) (ha : ν ≪ volume)
    (hi : Integrable (fun x ↦ x^2) ν) (hz : (∫ x, x ∂ν) = 0) :
    Comparison X μ := by
  subst ν
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hm := (h.meas 0).aemeasurable (μ := μ)
  have he : Integrable (fun ω ↦ X 0 ω ^ 2) μ := hi.comp_aemeasurable hm
  have h₀ : (∫ ω, X 0 ω ∂μ) = 0 := by
    exact (integral_map hm (f := fun x : ℝ ↦ x) (by fun_prop)).symm.trans hz
  have hp : 0 < ∫ ω, X 0 ω ^ 2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg (fun _ ↦ sq_nonneg _)) (fun hc ↦ ?_)
    have hh := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) he).mp hc.symm
    have hn : ∀ᵐ ω ∂μ, X 0 ω ≠ 0 := by
      have hw : μ.map (X 0) {(0:ℝ)} = 0 := ha (measure_singleton _)
      rw [Measure.map_apply (h.meas 0) (measurableSet_singleton _)] at hw
      rw [ae_iff]
      simp only [not_not]
      exact hw
    obtain ⟨ω,hω,hω'⟩ := (hh.and hn).exists
    exact (pow_ne_zero 2 hω') hω
  exact density_comparison ⟨h,(memLp_two_iff_integrable_sq
    (h.meas 0).aestronglyMeasurable).mpr he,h₀,hp⟩ ha

theorem gaussian (h : IID X μ) {v : ℝ≥0} (hv : 0 < v)
    (hl : μ.map (X 0) = gaussianReal 0 v) : Comparison X μ :=
  comparison_of_law h hl (gaussianReal_absolutelyContinuous _ hv.ne')
    IsGaussian.memLp_two_id.integrable_sq
    integral_id_gaussianReal

private theorem odd_integral (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) :
    (∫ x, f x) = 0 := by
  have he : (∫ x, f x) = -(∫ x, f x) := by
    calc
      _ = ∫ x, f (-x) := by rw [integral_neg_eq_self]
      _ = _ := by simp_rw [hf,integral_neg]
  linarith

theorem uniform (h : IID X μ) {a : ℝ} (ha : 0 < a)
    (hl : pdf.IsUniform (X 0) (Icc (-a) a) μ volume) : Comparison X μ := by
  have hm : volume (Icc (-a) a) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine comparison_of_law h rfl hl.absolutelyContinuous ?_ ?_
  · rw [hl.map_eq,ProbabilityTheory.cond]
    have hi : IntegrableOn (fun x : ℝ ↦ x^2) (Icc (-a) a) volume :=
      (show Continuous (fun x : ℝ ↦ x^2) by fun_prop).integrableOn_Icc
    exact Integrable.smul_measure hi (ENNReal.inv_ne_top.mpr hm)
  · rw [hl.map_eq,ProbabilityTheory.cond,integral_smul_measure,
      ← integral_indicator measurableSet_Icc]
    suffices he : (∫ x, (Icc (-a) a).indicator (fun y ↦ y) x) = 0 by rw [he,smul_zero]
    apply odd_integral
    intro x
    have he : -x ∈ Icc (-a) a ↔ x ∈ Icc (-a) a := by
      simp only [mem_Icc]; constructor <;> intro hx <;> constructor <;> linarith
    by_cases hx : x ∈ Icc (-a) a
    · rw [indicator_of_mem (he.mpr hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (mt he.mp hx),indicator_of_notMem hx,neg_zero]

/-- The parameter b is the positive rate, i.e. the reciprocal scale. -/
def laplaceLaw (b : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (b/2 * exp (-b * |x|))

private theorem laplace_second {b : ℝ} (hb : 0 < b) :
    Integrable (fun x ↦ x^2) (laplaceLaw b) := by
  let g := fun x : ℝ ↦ x^2 * exp (-b * |x|)
  have hp : IntegrableOn g (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < 2) one_pos hb).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [g,abs_of_pos (mem_Ioi.mp hx),rpow_two,rpow_one]
  have hi : Integrable g := by
    rw [← integrableOn_univ,← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_,hp⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [g,Function.comp_def,neg_sq,abs_neg,neg_preimage,neg_Iio,neg_zero] using hp
  unfold laplaceLaw
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hi.const_mul (b/2)).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [g]
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

theorem laplace (h : IID X μ) {b : ℝ} (hb : 0 < b)
    (hl : μ.map (X 0) = laplaceLaw b) : Comparison X μ := by
  refine comparison_of_law h hl (withDensity_absolutelyContinuous _ _) (laplace_second hb) ?_
  unfold laplaceLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply odd_integral
  intro x
  simp only [abs_neg,smul_neg]

#print axioms gaussian
#print axioms uniform
#print axioms laplace
end
end KiwiLean.P5b
