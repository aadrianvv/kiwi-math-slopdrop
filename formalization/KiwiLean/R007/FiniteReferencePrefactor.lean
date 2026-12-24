import KiwiLean.R007.FiniteReferenceScalar
import KiwiLean.R007.FiniteContinuousTransport
/-! The finite physical white-noise integral monitored at every real time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_continuous_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ C : ℝ) (U : ℝ → ℝ → Ω → ℝ), 0 ≤ θ ∧ 0 < C ∧
      (∀ T t, Measurable (U T t)) ∧ (∀ T w, Continuous (fun t => U T t w)) ∧
      (∀ T t, t ∈ Icc 0 T → ⇑(J (interior T t)) =ᵐ[P] U T t) ∧
      Tendsto (fun t => exp (θ*t)*P.real {w | ∀ x ∈ Icc 0 t, U t x w ≤ 0}) atTop (𝓝 C) := finite_continuous_of_grid_limit law (finite_reference_prefactor law)

end KiwiLean.R007.Gaussian
