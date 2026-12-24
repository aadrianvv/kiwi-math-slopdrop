import KiwiLean.R007.StationaryWhiteBoxes
import KiwiLean.R007.FinitePinAmplitudesAt
/-! Actual two-sided white-noise pin response, including all convergent moving heights. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem actual_pin_amplitudes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ : ℝ) (C : ℝ → ℝ), 0≤θ ∧ (∀ d,0<C d) ∧ Monotone C ∧
      ConcaveOn ℝ univ (log ∘ C) ∧ Continuous C ∧
      ∀ {D : ℝ → ℝ} {d : ℝ}, Tendsto D atTop (𝓝 d) →
         Tendsto (fun t => exp (θ*t)*pinMass P J t (D t)) atTop (𝓝 (C d)) := finite_pin_amplitudes_from_boxes law (stationary_white_boxes law)
#print axioms actual_pin_amplitudes
end KiwiLean.R007.Gaussian
