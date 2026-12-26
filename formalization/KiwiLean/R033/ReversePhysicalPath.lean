import KiwiLean.R033.ReverseObservation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The translated low-frequency half on the original dyadic world,
as a Borel map into continuous paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def reversePhysicalPath (F : FBM.{0} (1/2)) (h K : ℕ) (sg : Bool) (s : ℝ)
    (z : DyadicWorld F) : C(ℝ,ℝ) where
  toFun t := physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock K) false (t+(cutClock K-s))
  continuous_toFun := by
    unfold physicalHalfRead splitRead
    apply continuous_finsetSum
    intro i hi
    by_cases c : decide (cutClock K ≤ cutClock i) = false
    · simp only [ite_eq_left c,← clipped_refPulse F (mem_range.mp hi)]
      exact (PathLaw.cont _ _).comp (continuous_id.add continuous_const)
    · simp only [ite_eq_right c]
      exact continuous_const

theorem reversePhysicalPath_meas (F : FBM.{0} (1/2)) (h K : ℕ) (sg : Bool) (s : ℝ) :
    Measurable (reversePhysicalPath F h K sg s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun z : DyadicWorld F =>
    physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock K) false (t+(cutClock K-s)))
  unfold physicalHalfRead splitRead
  apply Finset.measurable_fun_sum
  intro i hi
  by_cases c : decide (cutClock K ≤ cutClock i) = false
  · simp only [ite_eq_left c,← clipped_refPulse F (mem_range.mp hi)]
    exact (PathLaw.meas _ _).comp ((cutSign_meas sg).comp (measurable_fst.comp (measurable_pi_apply i)))
  · simp only [ite_eq_right c]
    exact measurable_const

#print axioms reversePhysicalPath_meas
end KiwiLean.R033
