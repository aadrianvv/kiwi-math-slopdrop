import KiwiLean.R033.PricedPhysicalRows
import KiwiLean.R033.PhysicalBudgetDefinition
/-! Actual end observations remain Borel, including pathwise compact tests
and the entire normalized raw replacement budget. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem physical_signed_meas (F:FBM.{0} (1/2))(h:ℕ)(S:Set ℝ)(ne:S.Nonempty)
    {k l:ℝ→ℝ}(ck:Continuous k)(cl:Continuous l):MeasurableSet (physicalSignedEvent F h S k l):=by
  let e:=fun (i:ℕ)(y:DyadicWorld F)=>(y i).1
  have me(i):Measurable (e i):=measurable_fst.comp (measurable_pi_apply i)
  have m:=replica_pair_meas F h e me S ne ck cl
  exact (Measurable.of_eval (fun _:Fin (prefixCover h+1)=>measurable_id)) m

theorem normalized_budget_meas (F:FBM (1/2))(h:ℕ):Measurable (normalizedRightBudget F h):=by
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.mul ((physicalMark_meas F (2^i)).comp (measurable_pi_apply i))
#print axioms physical_signed_meas
#print axioms normalized_budget_meas
end KiwiLean.R033
