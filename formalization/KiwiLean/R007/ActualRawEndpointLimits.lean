import KiwiLean.R007.OriginalRawEndpointLimits
import KiwiLean.R007.ActualHardMarkedRate
/-! Same θ as genuine finite hard survival; actual two-ended soft raw probability
limits and independence in the literal finite white integral, not a surrogate process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem actual_raw_endpoint_limits {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P} (law:∀ y,HasLaw ⇑(J y) (gaussianReal 0 (‖y‖₊^2)) P):
    ∃θ C:ℝ,0≤θ ∧ 0<C ∧
    Tendsto (fun t=>exp (θ*t)*P.real {w|∀q:ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) ∧
    RawEndpointLimits J θ:=by
  obtain ⟨θ,C,ht,hc,h,lim⟩:=actual_hard_marked_rate law
  exact ⟨θ,C,ht,hc,h,raw_endpoint_limits_from_semigroup law hc h lim⟩
end KiwiLean.R007.Gaussian
