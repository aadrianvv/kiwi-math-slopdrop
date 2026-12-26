import KiwiLean.R007.StationaryPinAndWhole
import KiwiLean.R007.MatchedPinAlgebra
/-! The finite and stationary reference survival probabilities have a positive limiting ratio. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem finite_to_stationary_ratio {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    let F := fun t => P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}
    let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
    ∃ θ C D : ℝ, 0 ≤ θ ∧ 0 < C ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t)*F t) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t => F t/G t) atTop (𝓝 (C/D)) := finite_ratio_of_pin_limits law (stationary_pin_and_whole law law')
end KiwiLean.R007.Gaussian
