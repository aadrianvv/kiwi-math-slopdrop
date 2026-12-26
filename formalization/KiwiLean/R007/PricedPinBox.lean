import KiwiLean.R007.PinSandwich
import KiwiLean.R007.ExteriorBoxMass
/-! Divide the genuine exterior rectangle comparison by the probability of its independent pins (positive for a nonempty interval). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem priced_pin_box {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {t : ℝ} (ht : 0 ≤ t)
    (θ l r : ℝ) (hlr : l<r) :
    exp (θ*t) * P.real (finiteGrid J t (-r)) ≤ exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r ∧
    exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r ≤ exp (θ*t) * P.real (finiteGrid J t (-l)) := by
  have H := pin_box_sandwich law ht l r
  rw [white_box_mass law ht] at H
  refine ⟨(le_div_iff₀ (independentPinMass_pos hlr)).mpr ?_, (div_le_iff₀ (independentPinMass_pos hlr)).mpr ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left H.1 (exp_pos _).le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left H.2 (exp_pos _).le
#print axioms priced_pin_box
end KiwiLean.R007.Gaussian
