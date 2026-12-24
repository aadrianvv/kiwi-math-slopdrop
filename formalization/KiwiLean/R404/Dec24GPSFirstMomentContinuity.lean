import KiwiLean.R404.Dec24GPSNativeAreaCell
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity cells from microscopic first moments, not from symmetries.
Truncating the *individual* area test at one avoids any hidden uniform
integrability assumption on random total masses. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Z E : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

def cappedAreaTest (A : Z → FiniteMeasure E) (ca : Continuous A) (φ : E →ᵇ ℝ≥0) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min 1 ((A z).testAgainstNN φ : ℝ),
      continuous_const.min (NNReal.continuous_coe.comp ((FiniteMeasure.continuous_testAgainstNN_eval φ).comp ca))⟩ 1
    (by intro x y; change dist (min 1 (↑((A x).testAgainstNN φ) : ℝ)) (min 1 (↑((A y).testAgainstNN φ) : ℝ)) ≤ 1
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith [min_le_left (1:ℝ) (↑((A x).testAgainstNN φ) : ℝ),
          min_le_left (1:ℝ) (↑((A y).testAgainstNN φ) : ℝ),
          le_min zero_le_one ((A x).testAgainstNN φ).coe_nonneg,
          le_min zero_le_one ((A y).testAgainstNN φ).coe_nonneg])

theorem null_area_from_microscopic_first_moments (A : Z → FiniteMeasure E) (ca : Continuous A)
    {μn : ℕ → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z} (weak : Tendsto μn atTop (𝓝 μ))
    (s : Set E) (ms : MeasurableSet s)
    (thin : ∀ ε : ℝ, 0 < ε → ∃ φ : E →ᵇ ℝ≥0, (∀ x∈s, 1 ≤ φ x) ∧
       ∀ᶠ n in atTop, (∫ z, cappedAreaTest A ca φ z ∂(μn n : Measure Z)) ≤ ε) :
    ∀ᵐ z ∂(μ : Measure Z), (A z : Measure E) s = 0 := by
  let g (z : Z) := min 1 ((A z : Measure E).real s)
  have mar := finite_area_measurable_of_continuous ca
  have mg : Measurable g := measurable_const.min
    (ENNReal.measurable_toReal.comp ((Measure.measurable_coe ms).comp (measurable_subtype_coe.comp mar)))
  have ge (z : Z) : 0 ≤ g z := le_min zero_le_one measureReal_nonneg
  have gi : Integrable g (μ : Measure Z) :=
    (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ge z)]; exact min_le_left _ _)
  have intzero : (∫ z, g z ∂(μ : Measure Z)) = 0 := by
    apply le_antisymm _ (integral_nonneg ge)
    by_contra! h
    obtain ⟨φ,one,small⟩ := thin _ (half_pos h)
    have pw (z : Z) : g z ≤ cappedAreaTest A ca φ z := by
      let m := A z
      have major : (m : Measure E) s ≤ ∫⁻ x, (φ x : ℝ≥0∞) ∂(m : Measure E) := by
        rw [←lintegral_indicator_one ms]
        apply lintegral_mono
        intro x
        by_cases hx : x∈s
        · rw [Set.indicator_of_mem hx,Pi.one_apply]
          exact ENNReal.coe_le_coe.mpr (one x hx)
        · simp [hx]
      rw [←FiniteMeasure.testAgainstNN_coe_eq] at major
      change min 1 ((m : Measure E).real s) ≤ min 1 (↑(m.testAgainstNN φ) : ℝ)
      have t := ENNReal.toReal_mono (b := ((m.testAgainstNN φ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top major
      exact min_le_min_left _ t
    have conv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (cappedAreaTest A ca φ)
    have hlim := le_of_tendsto conv small
    have fi : Integrable (cappedAreaTest A ca φ) (μ : Measure Z) := (cappedAreaTest A ca φ).integrable (μ := (μ : Measure Z))
    have comp := integral_mono gi fi pw
    linarith
  have zeros := (integral_eq_zero_iff_of_nonneg ge gi).mp intzero
  filter_upwards [zeros] with z hz
  change min 1 ((A z : Measure E).real s) = 0 at hz
  have real0 : (A z : Measure E).real s = 0 := by
    by_contra ne
    exact (lt_min zero_lt_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm ne))).ne' hz
  exact (ENNReal.toReal_eq_zero_iff _).mp real0 |>.resolve_right (measure_ne_top _ _)

#print axioms null_area_from_microscopic_first_moments
end KiwiLean.R404.UnmarkedArea
end
