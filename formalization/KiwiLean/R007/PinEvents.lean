import KiwiLean.R007.PinIdentification
import KiwiLean.R007.PinBoxes
import KiwiLean.R007.PinReadouts
import KiwiLean.R007.PinBorelBoxes
/-! Equality of the actual killed endpoint rectangle and its exterior white-noise interpretation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem equal_rectangle {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P')
    {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    let Z := state J' hidden
    P.real (freeGrid J T ∩ whiteBox J T a b) =
      (P'.restrict (window Z readout (grid T) 0)).real
        (((leftRead ∘ Z 0) ⁻¹' Icc a b) ∩ ((rightRead ∘ Z T) ⁻¹' Icc a b)) := by
  let Z := state J' hidden
  have hm : MeasurableSet (((leftRead ∘ Z 0) ⁻¹' Icc a b) ∩ ((rightRead ∘ Z T) ⁻¹' Icc a b)) := by
    have l : Measurable leftRead := by unfold leftRead;fun_prop
    have r : Measurable rightRead := by unfold rightRead;fun_prop
    exact ((l.comp (state_meas J' hidden 0)) measurableSet_Icc).inter ((r.comp (state_meas J' hidden T)) measurableSet_Icc)
  change P.real (freeGrid J T ∩ whiteBox J T a b) = (P'.restrict (window Z readout (grid T) 0)).real _
  rw [measureReal_restrict_apply hm]
  apply congrArg ENNReal.toReal
  have H := (white_causal_joint_law law law' hT).measure_mem_eq (s:=boxTests a b) (measurable_boxTests a b)
  refine H.trans (measure_congr ?_)
  filter_upwards [lpin_ae J' 0,rpin_ae J' T] with w L R
  change ((∀ q, J' ((hidden 0).load (grid T q)) w ≤ 0) ∧
    ∀ e : Bool, J' (if e then rightPin T else leftPin 0) w ∈ Icc a b) =
    ((leftRead (Z 0 w) ∈ Icc a b ∧ rightRead (Z T w) ∈ Icc a b) ∧
      ∀ q, J' ((hidden 0).load (0+grid T q)) w ≤ 0)
  simp only [zero_add,Bool.forall_bool]
  change ((∀ q, J' ((hidden 0).load (grid T q)) w ≤ 0) ∧
      J' (leftPin 0) w ∈ Icc a b ∧ J' (rightPin T) w ∈ Icc a b) = _
  rw [L,R]
  exact propext and_comm
#print axioms equal_rectangle
end KiwiLean.R007.Gaussian
