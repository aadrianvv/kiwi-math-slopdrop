import KiwiLean.R007.FinitePinTransfer
import KiwiLean.R007.PinRectangles
/-! Remove the independent padding from the stationary Gaussian moving
average. The resulting limit is for the literal white-noise integral over
[0,T], not the full-line field restricted to this interval or a logarithmic
decay rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_prefactor {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ, 0 ≤ θ ∧ 0 < C ∧ Tendsto (fun t => exp (θ*t) *
      P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,hθ,R⟩ := white_rectangle_prefactor law L'
  obtain ⟨C,hC,lim⟩ := finite_reference_prefactor_at law R
  exact ⟨θ,C,hθ,hC,lim⟩

#print axioms finite_reference_prefactor
end KiwiLean.R007.Gaussian
