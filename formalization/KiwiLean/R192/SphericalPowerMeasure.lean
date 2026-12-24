import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # R192 §5: weighted spherical measure of a measurable vector field -/
namespace KiwiLean.R192.SphericalPowerMeasure
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def direction (v : E) : E := ‖v‖⁻¹ • v

def radialWeight (p : ℝ) (v : E) : ℝ≥0∞ := ENNReal.ofReal (‖v‖ ^ p)

def sphericalMeasure (p : ℝ) (f : Ω → E) (μ : Measure Ω) : Measure E :=
  (μ.withDensity (fun a => radialWeight p (f a))).map (direction ∘ f)

theorem measurable_direction : Measurable (direction : E → E) :=
  measurable_id.norm.inv.smul measurable_id

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem measurable_radialWeight {p : ℝ} (hp : 0 ≤ p) : Measurable (radialWeight (E := E) p) :=
  (continuous_norm.rpow_const (fun _ => Or.inr hp)).measurable.ennreal_ofReal

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem norm_direction_of_ne_zero {v : E} (hv : v ≠ 0) : ‖direction v‖ = 1 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  simp [direction, norm_smul, hn.ne']

theorem sphericalMeasure_finite {f : Ω → E} (hf : Measurable f) (p : ℝ) (μ : Measure Ω)
    (hfin : (∫⁻ a, radialWeight p (f a) ∂μ) ≠ ∞) :
    IsFiniteMeasure (sphericalMeasure p f μ) := by
  constructor
  rw [sphericalMeasure, Measure.map_apply (measurable_direction.comp hf) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hfin.lt_top

theorem supported_on_unit_sphere {f : Ω → E} (hf : Measurable f) (μ : Measure Ω)
    {p : ℝ} (hp : 0 < p) :
    sphericalMeasure p f μ {v | ‖v‖ ≠ 1} = 0 := by
  have hm : MeasurableSet {v : E | ‖v‖ ≠ 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.compl
  have hd := measurable_direction.comp hf
  rw [sphericalMeasure, Measure.map_apply hd hm, withDensity_apply _ (hd hm)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (hd hm)] with a ha
  by_cases h : f a = 0
  · simp [radialWeight, h, Real.zero_rpow hp.ne']
  · exact False.elim (ha (norm_direction_of_ne_zero h))

theorem power_integral_eq {f : Ω → E} (hf : Measurable f) (μ : Measure Ω)
    {p : ℝ} (hp : 0 < p) (x : E) :
    (∫⁻ u, ENNReal.ofReal (|⟪u, x⟫_ℝ| ^ p) ∂sphericalMeasure p f μ) =
    ∫⁻ a, ENNReal.ofReal (|⟪f a, x⟫_ℝ| ^ p) ∂μ := by
  have hm : Measurable (fun u : E => ENNReal.ofReal (|⟪u, x⟫_ℝ| ^ p)) :=
    (((continuous_id.inner continuous_const).abs.rpow_const (fun _ => Or.inr hp.le)).measurable).ennreal_ofReal
  have hd := measurable_direction.comp hf
  rw [sphericalMeasure, lintegral_map hm hd]
  have hw : Measurable (fun a => radialWeight p (f a)) := (measurable_radialWeight hp.le).comp hf
  have hmd : Measurable (fun a => ENNReal.ofReal (|⟪(direction ∘ f) a, x⟫_ℝ| ^ p)) := hm.comp hd
  rw [lintegral_withDensity_eq_lintegral_mul μ hw hmd]
  apply lintegral_congr
  intro a
  by_cases h : f a = 0
  · simp [radialWeight, direction, h, Real.zero_rpow hp.ne']
  · have hn : 0 < ‖f a‖ := norm_pos_iff.mpr h
    change ENNReal.ofReal (‖f a‖ ^ p) * ENNReal.ofReal (|⟪direction (f a), x⟫_ℝ| ^ p) = _
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _), ← Real.mul_rpow hn.le (abs_nonneg _)]
    congr 2
    rw [direction, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hn),
      ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

end
end KiwiLean.R192.SphericalPowerMeasure
