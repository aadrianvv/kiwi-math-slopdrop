import KiwiLean.R007.WeightedReference
import Mathlib.MeasureTheory.Measure.Prod
/-! Average a bounded Borel raw cap over its own independent residual sheet.
No disintegration choice or almost-everywhere version in the state parameter
is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal
abbrev RawCap (E : Type) [MeasurableSpace E] :=
  {H : State × E → ℝ≥0∞ // Measurable H ∧ ∀ x,H x≤1}

theorem cap_integral_le_one {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (H : RawCap E) (s : State) : ∫⁻ y,H.val (s,y) ∂μ ≤ 1 := by
  calc
    _ ≤ ∫⁻ _ : E,(1:ℝ≥0∞) ∂μ := lintegral_mono fun y => H.property.2 _
    _ = _ := by simp

def privateCap {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (H : RawCap E) : StateCap :=
  ⟨fun s => (∫⁻ y,H.val (s,y) ∂μ).toReal, H.property.1.lintegral_prod_right'.ennreal_toReal,fun s => by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (cap_integral_le_one μ H s)).trans_eq ENNReal.toReal_one⟩

theorem privateCap_value {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (H : RawCap E) (s : State) : ∫⁻ y,H.val (s,y) ∂μ = ENNReal.ofReal ((privateCap μ H).val s) :=
  (ENNReal.ofReal_toReal ((cap_integral_le_one μ H s).trans_lt ENNReal.one_lt_top).ne).symm
#print axioms privateCap_value
end KiwiLean.R007.Gaussian
