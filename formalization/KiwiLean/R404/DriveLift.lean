import KiwiLean.R404.DriveStep

/-! At the physical clocks the sampled real driver accumulates
the exact tip lifts. Strict chart contraction rules out a hidden
multiple of a turn at a zero-duration step. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def turn (j : ℕ) := motion (P.rule (P.stage j ω)) ω

theorem prefix_sum (j k n : ℕ) :
    (stats P.toPlan (clock P ω (j+k)) (fun _ _ => 1) (k+n) (P.stage j ω) ω).1 =
      ∑ i ∈ Finset.range k, turn P ω (j+i) := by
  induction k generalizing j with
  | zero =>
    rw [after P.toPlan (clock P ω (j+0)) (0+n) (y:=P.stage j ω) ω le_rfl]
    simp
  | succ k ih =>
    let t := clock P ω (j+(k+1))
    have step := P.route (P.stage j ω) ω
    have d := P.toPlan.step j ω
    have e := ih (j+1)
    rw [show j+1+k = j+(k+1) by omega] at e
    rw [Finset.sum_range_succ']
    have shift : (∑ i ∈ Finset.range k, turn P ω (j+(i+1))) =
        ∑ i ∈ Finset.range k, turn P ω (j+1+i) :=
      Finset.sum_congr rfl fun i _ => by rw [show j+(i+1)=j+1+i by omega]
    rw [shift,← e,Nat.add_zero j]
    by_cases hz : (P.view (P.stage j ω)).state.clock < t
    · cases active : P.rule (P.stage j ω) with
      | halt =>
        have eq := time_constant P.toPlan ω j active (k+1)
        exact (hz.ne eq.symm).elim
      | go _ r =>
        rw [active] at d
        rw [Nat.succ_add,stats,ite_eq_left hz,active,d]
        simp only [turn,active,motion,Decision.dest,Prod.fst_add,one_mul,add_comm]
    have late : t ≤ (P.view (P.stage j ω)).state.clock := le_of_not_gt hz
    have same : t ≤ (P.view (P.stage (j+1) ω)).state.clock :=
      late.trans (time_mono P.toPlan ω (Nat.le_succ j))
    have stop : time P.toPlan ω (j+1) ≤ t :=
      time_mono P.toPlan ω (by omega : j+1 ≤ j+(k+1))
    have zero : turn P ω j = 0 := no_stall step (sub_eq_zero.mpr (by
      rw [← d]
      exact le_antisymm (stop.trans late) (time_mono P.toPlan ω (Nat.le_succ j))))
    rw [after P.toPlan t _ _ same,after P.toPlan t _ _ late,zero,add_zero]

theorem real_lift (j : ℕ) (hj : j ≤ U.ncard) :
    start P ω j = ∑ i ∈ Finset.range j, turn P ω i := by
  have e := prefix_sum P ω 0 j (U.ncard-j)
  simp only [zero_add,Nat.add_sub_of_le hj] at e
  exact e

theorem start_step (j : ℕ) (hj : j < U.ncard) :
    start P ω (j+1) - start P ω j = turn P ω j := by
  rw [real_lift P ω _ hj,real_lift P ω _ hj.le,Finset.sum_range_succ,add_sub_cancel_left]

end ChartPlan
#print axioms ChartPlan.start_step

end
end KiwiLean.R404.Triangular.Drive
