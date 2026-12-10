module

public import KiwiLean.Wave36_4Support.Wave36_4Clocks

@[expose] public section

open scoped Topology
open Filter MeasureTheory Set Real
namespace KiwiLean.Wave36_4

/-- The probability calculation itself rules out an infinite waiting
time. This precedes, and does not assume, identification with the
already finite mark selected by the coordinate-stabilization proof. -/
theorem tagged_jump_ae_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : Ω → ℝ) (τ : Ω → WithTop ℝ) (W : TaggedWindow Ω)
    (hFirst : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ,
      FirstPositive (W.start y ω) (W.before y ω) ∧ FirstPositive (R ω) (W.after y ω))
    (hTrace : ∀ y : ℝ, 0 ≤ y → ∀ᵐ ω ∂μ, ((y : WithTop ℝ) < τ ω) ↔
      R ω ∈ W.before y ω ∧
        StationaryBarrierTrace (R ω) (W.before y ω) (W.marks y ω) (W.after y ω))
    (hClock : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | W.start y ω ∈ A ∧ startSurvives W y ω ∧ emptyStrip W y ω} =
        (clock.prod (clock.prod clock)).real (clockEvent A y)) :
    ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
  have H := tagged_event_joint_survival μ R (fun y ω => (y : WithTop ℝ) < τ ω)
    W hFirst hTrace
    (fun y hy A hA => (hClock y hy A hA).trans (independent_clock_probability A hA y hy))
  have HS (y : ℝ) (hy : 0 ≤ y) :
      μ.real {ω | (y : WithTop ℝ) < τ ω} = exp (-y)/(1+y) := by
    rw [← marginal_survival y hy]
    simpa only [mem_univ,true_and,univ_inter] using H y hy univ MeasurableSet.univ
  let S := {ω | τ ω = ⊤}
  have HB : ∀ᶠ y : ℝ in atTop, μ.real S ≤ exp (-y)/(1+y) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [← HS y hy]
    apply measureReal_mono (h₂ := measure_ne_top μ _)
    intro ω hw
    change τ ω = ⊤ at hw
    change (y : WithTop ℝ) < τ ω
    rw [hw]
    exact WithTop.coe_lt_top y
  have HZero : μ.real S = 0 :=
    (ge_of_tendsto marginal_survival_tends_to_zero HB).antisymm measureReal_nonneg
  apply ae_iff.mpr
  have HMeasure := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp HZero
  simpa only [not_not] using HMeasure

#print axioms tagged_jump_ae_finite
end KiwiLean.Wave36_4
