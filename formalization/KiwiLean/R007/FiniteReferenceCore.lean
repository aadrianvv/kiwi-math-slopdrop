import KiwiLean.R007.StationaryWhiteBoxes
import KiwiLean.R007.FiniteReferenceComposition
/-! The true finite white-noise survival has a positive leading coefficient. Computational elaboration and the full transitive axiom audit are in separate files. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ, 0 ≤ θ ∧ 0 < C ∧ Tendsto (fun t => exp (θ*t) *
      P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C) := finite_reference_of_stationary_boxes law (stationary_white_boxes law)
end KiwiLean.R007.Gaussian
