module

public import KiwiLean.P5a.UpperReduction
public import KiwiLean.P5a.WalkMaximum

/-! A constant-probability estimate at one deterministic root per dyadic
horizon suffices for the upper estimate at all horizons. -/
@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory Filter Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem ClockLaw.upper_of_occupation (h : ClockLaw X μ) (hr : FixedRootEstimate X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, meanLis X μ n ≤ C * target n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  exact h.upper_of_root hr (h.toIID.dyadic_localization h.square h.centered)

theorem CenteredWalk.upper_of_occupation (h : CenteredWalk X μ)
    (hu : ∀ Y : ℕ → Ω → ℝ, ClockLaw Y μ → FixedRootEstimate Y μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, meanLis X μ n ≤ C * target n := by
  obtain ⟨c,hc,hY⟩ := h.normalize
  simpa only [meanLis_scale_pos hc] using hY.upper_of_occupation (hu _ hY)

end KiwiLean.P5a
