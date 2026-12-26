import KiwiLean.R007.CuspUnitSupport
import KiwiLean.R007.ExteriorBoxMass
/-! A pinned negative unit event of strictly positive mass independent of the exterior endpoint box. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
def unitHard (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) : Set Ω :=
  {w | ∀ q : ℚ, J (interior 1 (grid 1 q)) w ≤ -1}

include law in
theorem unitHard_pos : 0 < P.real (unitHard J) :=
  cusp_unit_support law (-1)

def pinnedNegative (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) : Set Ω :=
  unitHard J ∩ whiteBox J 1 (-1) 0

include law in
theorem pinnedNegative_pos : 0 < P.real (pinnedNegative J) := by
  let E := pinnedNegative J
  change 0 < P.real E
  let A := {y : ℝ → ℝ | ∀ i : ℚ, y (grid 1 i) ≤ -1}
  let B := {y : Bool → ℝ | ∀ i, y i ∈ Icc (-1) 0}
  have ma : MeasurableSet A := by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mb : MeasurableSet B := by
    simp only [B,ofPred_forall];exact MeasurableSet.iInter fun i => (measurable_pi_apply _) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((independent_endpoints law 1).measure_inter_preimage_eq_mul A B ma mb)
  rw [ENNReal.toReal_mul] at H
  change P.real E = P.real (unitHard J) * P.real (whiteBox J 1 (-1) 0) at H
  rw [white_box_mass law zero_le_one] at H
  rw [H]
  exact mul_pos (unitHard_pos law) (independentPinMass_pos (by norm_num : (-1:ℝ)<0))

#print axioms unitHard_pos
#print axioms pinnedNegative_pos
end KiwiLean.R007.Gaussian
