import KiwiLean.R404.DriveOccupancy
import KiwiLean.R404.DriveLift
import KiwiLean.R404.DriveHit

/-! Charging time inside the innermost layer to pathwise
occupation. Inactive rounds have no charge, even if a prescribed
position is visited many times after stopping. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def fee (j : ℕ) :=
  if hj : j < U.ncard then 4*K*mesh ε*visitCost ε
    (P.toPlan.trace.block (⟨j,hj⟩,P.toPlan.trace.label j ω)) else 0

theorem fee_nonneg (ep : 0 < ε) (kp : 1 ≤ K) (j : ℕ) : 0 ≤ fee P ω j := by
  unfold fee
  split
  · have := mesh_pos ep
    exact mul_nonneg (by positivity) (visitCost_nonneg ep _)
  exact le_rfl

theorem fee_sum :
    ∑ j ∈ Finset.range U.ncard, fee P ω j =
      4*K*mesh ε*visits P.toPlan.trace ε ω := by
  rw [← Fin.sum_univ_eq_sum_range,visits,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt

theorem fee_bound (ep : 0 < ε) (kp : 1 ≤ K) {j : ℕ} (hj : j < U.ncard)
    (low : theta P.toPlan ω j ≤ 2*K*mesh ε) : inc P ω j ≤ fee P ω j := by
  let i : P.toPlan.trace.Index := (⟨j,hj⟩,P.toPlan.trace.label j ω)
  let B := P.toPlan.trace.block i
  have start_eq : B.start = (P.view (P.stage j ω)).state := P.toPlan.time hj.le ω
  have end_eq : B.next ω = (P.view (P.stage (j+1) ω)).state := P.toPlan.time hj ω
  have elapsed : dt B.start (B.next ω) = inc P ω j := by rw [start_eq,end_eq]; rfl
  by_cases active : B.Active
  · have up := mesh_pos ep
    have low' : B.start.angle ≤ 2*K*mesh ε := by rw [start_eq];exact low
    have den : max B.start.angle (mesh ε) ≤ 2*K*mesh ε :=
      max_le low' (by linarith only [up,mul_le_mul_of_nonneg_right kp up.le])
    apply (duration_bounds P ω j).2.trans
    rw [fee,dite_eq_left hj]
    change _ ≤ 4*K*mesh ε*visitCost ε B
    rw [visitCost,ite_eq_left active,← mul_div_assoc,le_div_iff₀ (lt_max_of_lt_right up)]
    linarith only [mul_le_mul_of_nonneg_left den (sq_nonneg (mesh ε))]
  have eq : B.next ω = B.start := by_contra fun ne => active ⟨ω,rfl,ne⟩
  rw [← elapsed,eq,dt,sub_self]
  exact fee_nonneg P ω ep kp j

end ChartPlan
#print axioms ChartPlan.fee_bound

end
end KiwiLean.R404.Triangular.Drive
