import KiwiLean.R007.PinRectangles
/-! Supply the actual causal state on its own probability space before comparing it with the original field. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem stationary_white_boxes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ : ℝ, 0≤θ ∧ ∀ l r : ℝ, l<r → ∃ z : ℝ,0<z ∧
       Tendsto (fun t => exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t l r)/independentPinMass l r) atTop (𝓝 z) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  exact white_rectangle_prefactor law L'
#print axioms stationary_white_boxes
end KiwiLean.R007.Gaussian
