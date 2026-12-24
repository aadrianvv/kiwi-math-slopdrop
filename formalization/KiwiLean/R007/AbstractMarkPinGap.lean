import KiwiLean.R007.MarkSetGap
import KiwiLean.R007.PinStability
import KiwiLean.R007.PinBoxOrder
/-! An arbitrary internal event, not necessarily even a path event, loses at most the unmarked pin-boundary gap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem pin_gap_of_joint_factor {M : Set Ω} (mm : MeasurableSet M) {T ε : ℝ} (hT : 0 ≤ T) (he : 0≤ε)
    (hp : 0 < P.real (whiteBox J T 0 ε))
    (factor : ∀ d : ℝ, P.real ((M ∩ finiteGrid J T d) ∩ whiteBox J T 0 ε) =
      P.real (M ∩ finiteGrid J T d)*P.real (whiteBox J T 0 ε)) :
    let B := whiteBox J T 0 ε
    let e := P.real (M ∩ finiteGrid J T 0) - P.real ((M ∩ freeGrid J T) ∩ B) / P.real B
    0 ≤ e ∧ e ≤ pinMass P J T 0 - pinMass P J T (-ε) := by
  let B := whiteBox J T 0 ε
  obtain ⟨lo,hi⟩ := pin_box_event_order (J:=J) hT 0 ε
  rw [neg_zero] at hi
  have lower : P.real (M ∩ finiteGrid J T (-ε)) * P.real B ≤ P.real ((M ∩ freeGrid J T) ∩ B) := by
    rw [←factor (-ε)]
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [lo] with w H
    intro h
    exact ⟨⟨h.1.1,(H ⟨h.1.2,h.2⟩).1⟩,h.2⟩
  have upper : P.real ((M ∩ freeGrid J T) ∩ B) ≤ P.real (M ∩ finiteGrid J T 0) * P.real B := by
    rw [←factor 0]
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hi] with w H
    intro h
    exact ⟨⟨h.1.1,(H ⟨h.1.2,h.2⟩).1⟩,h.2⟩
  have incl : finiteGrid J T (-ε) ⊆ finiteGrid J T 0 :=
    fun w h i => (h i).trans (mul_le_mul_of_nonneg_right (neg_nonpos.mpr he) (add_nonneg (exp_pos _).le (exp_pos _).le))
  have gap := marked_set_gap (μ:=P) incl (measurable_finiteGrid T (-ε)) mm
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr upper),
    (sub_le_sub_left ((le_div_iff₀ hp).mpr lower) _).trans gap⟩

#print axioms pin_gap_of_joint_factor
end KiwiLean.R007.Gaussian
