import KiwiLean.R007.PinBoxOrder
import KiwiLean.R007.PinBoxFactors
/-! An actual almost-sure inclusion in each direction for a finite pin box.
All comparisons are made before taking probabilities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
theorem pin_box_sandwich [IsProbabilityMeasure P] (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    P.real (finiteGrid J T (-b)) * P.real (whiteBox J T a b) ≤ P.real (freeGrid J T ∩ whiteBox J T a b) ∧
    P.real (freeGrid J T ∩ whiteBox J T a b) ≤ P.real (finiteGrid J T (-a)) * P.real (whiteBox J T a b) := by
  obtain ⟨l,r⟩ := pin_box_event_order (J:=J) hT a b
  constructor
  · exact (pin_factor law T (-b) a b).symm.le.trans
      (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae l))
  · exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae r)).trans
      (pin_factor law T (-a) a b).le
#print axioms pin_box_sandwich
end KiwiLean.R007.Gaussian
