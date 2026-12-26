import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Portmanteau lower bound for extended-valued nonnegative
integrands, allowing a singularity on the diagonal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal
namespace Newton

variable {E : Type*} [MeasurableSpace E]

lemma tail_volume (u : ℝ≥0∞) :
    (volume.restrict (Ioi (0:ℝ))) {t | ENNReal.ofReal t < u} = u := by
  have H : MeasurableSet {t : ℝ | ENNReal.ofReal t < u} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [Measure.restrict_apply H]
  by_cases e : u = ∞
  · simp [e]
  have E : {t : ℝ | ENNReal.ofReal t < u} ∩ Ioi 0 = Ioo 0 u.toReal := by
    ext t
    by_cases h : 0 < t
    · simp [h,ENNReal.ofReal_lt_iff_lt_toReal h.le e]
    simp [h]
  rw [E,Real.volume_Ioo,sub_zero,ENNReal.ofReal_toReal e]

lemma full_layer (μ : Measure E) [SFinite μ] {f : E → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ t in Ioi (0:ℝ), μ {x | ENNReal.ofReal t < f x} := by
  let G := fun (x : E) (t : ℝ) => ({u : ℝ | ENNReal.ofReal u < f x}).indicator
    (fun _ => (1:ℝ≥0∞)) t
  have H : Measurable (Function.uncurry G) := by
    exact (measurable_const (a := (1:ℝ≥0∞))).indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (m.comp measurable_fst))
  have A (x : E) : (∫⁻ t in Ioi (0:ℝ), G x t) = f x := by
    unfold G
    rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      setLIntegral_const,one_mul,tail_volume]
  have B (t : ℝ) : (∫⁻ x, G x t ∂μ) = μ {x | ENNReal.ofReal t < f x} := by
    change (∫⁻ x, ({x | ENNReal.ofReal t < f x}).indicator (fun _ => (1:ℝ≥0∞)) x ∂μ) = _
    rw [lintegral_indicator (measurableSet_lt measurable_const m),setLIntegral_const,one_mul]
  have J := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0:ℝ))) H.aemeasurable
  simpa only [A,B] using J

theorem weak_lsc [PseudoMetricSpace E] [OpensMeasurableSpace E]
    {μ : ProbabilityMeasure E} {P : ℕ → ProbabilityMeasure E}
    (L : Tendsto P atTop (𝓝 μ)) {f : E → ℝ≥0∞} (h : LowerSemicontinuous f) :
    (∫⁻ x, f x ∂μ) ≤ liminf (fun n => ∫⁻ x, f x ∂P n) atTop := by
  simp_rw [full_layer _ h.measurable]
  refine le_trans (lintegral_mono fun t =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto L (h.isOpen_preimage (ENNReal.ofReal t))) ?_
  exact lintegral_liminf_le fun n => Antitone.measurable fun s t st =>
    measure_mono fun _ h' => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal st) h'

end Newton
end KiwiLean.S0003
