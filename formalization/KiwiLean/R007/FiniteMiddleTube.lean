import KiwiLean.R007.MiddleTubeInterface
import KiwiLean.R007.ContinuousUnitContact
/-! Remove every near-boundary point in the bona fide monitored Gaussian middle
at once. The geometric tail is *relative to survival*, uniformly in the
physical cutoff T and the continuous nonnegative boundary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem finite_middle_tube {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    FullMiddleBandPrice P (fun T t=>J (interior T t)) :=
  whole_middle_band (X:=fun T t=>J (interior T t)) (finite_continuous_unit_contact law)
end KiwiLean.R007.Gaussian
