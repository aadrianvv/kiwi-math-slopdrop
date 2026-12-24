import KiwiLean.S0005.AxisCompensated
import KiwiLean.S0005.AxisBridge

/-! # One scalar coordinate of direction recovers the joint radial occupation

For every dimension d ≥ 2 and every unit vector e, the angular observation
is the probability distribution of ⟪W,e⟫/‖W‖ under unit time. From this
measure we recover the joint distribution of squared distance and that
coordinate, almost surely, by a Borel map. -/
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory Fold
set_option autoImplicit false

theorem Brownian.recover_scalar {d : ℕ} (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ → Ω → Space d} (h : Brownian μ W) :
    ∃ D : ScalarLaw → AxisLaw, @Measurable _ _ (borel ScalarLaw) (borel AxisLaw) D ∧
      ∀ᵐ ω ∂μ, D (observe (axial e he W) ω) =
        unitTime.map (fun t => (‖W t ω‖^2,proj e (W t ω))) :=
  h.scalar_of_moments hd he (h.moments (heat hd he))

#print axioms Brownian.recover_scalar
end KiwiLean.S0005.Axis.Polar
