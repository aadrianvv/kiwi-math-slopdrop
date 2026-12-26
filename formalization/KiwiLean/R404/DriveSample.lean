import KiwiLean.R404.DriveStrict
import KiwiLean.R404.DriveCharts
import KiwiLean.R404.DriveClock

/-! At each actual conformal clock the direction of the pointed chart
is exactly the initial direction rotated by the sampled real driver. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def angle (j : ℕ) := (P.charts (P.stage j ω)).d

theorem at_clock (j k n : ℕ) :
    angle P ω (j+k) = angle P ω j *
      ray (stats P.toPlan (time P.toPlan ω (j+k))
        (fun _ _ => 1) (k+n) (P.stage j ω) ω).1 := by
  induction k generalizing j with
  | zero =>
    rw [after P.toPlan (time P.toPlan ω (j+0)) (0+n) (y:=P.stage j ω) ω le_rfl]
    simp [ray_exp]
  | succ k ih =>
    let t := time P.toPlan ω (j+(k+1))
    have step := P.route (P.stage j ω) ω
    have d := P.toPlan.step j ω
    have e := ih (j+1)
    rw [show j+1+k = j+(k+1) by omega] at e
    by_cases hz : (P.view (P.stage j ω)).state.clock < t
    · cases active : P.rule (P.stage j ω) with
      | halt =>
        have eq := time_constant P.toPlan ω j active (k+1)
        exact (hz.ne eq.symm).elim
      | go _ r =>
        rw [active] at step d
        have a : angle P ω (j+1) = angle P ω j * ray (r.tip ω) := by
          rw [angle,d]
          exact step.angle
        rw [a,d] at e
        change _ = _ * ray (stats P.toPlan t _ _ _ _).1
        rw [Nat.succ_add,stats,ite_eq_left hz,active]
        simp only [Prod.fst_add,one_mul,ray_add,← mul_assoc]
        exact e
    have late : t ≤ (P.view (P.stage j ω)).state.clock := le_of_not_gt hz
    have same : t ≤ (P.view (P.stage (j+1) ω)).state.clock :=
      late.trans (time_mono P.toPlan ω (Nat.le_succ j))
    have stop : time P.toPlan ω (j+1) ≤ t :=
      time_mono P.toPlan ω (by omega : j+1 ≤ j+(k+1))
    have zero := no_stall step (sub_eq_zero.mpr (by
      rw [← d]
      exact le_antisymm (stop.trans late) (time_mono P.toPlan ω (Nat.le_succ j))))
    have eq : angle P ω (j+1) = angle P ω j := by
      have a := step.angle
      rw [zero,← d] at a
      simpa only [angle,ray_exp,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using a
    rw [after P.toPlan t _ _ same,eq] at e
    rw [after P.toPlan t _ _ late]
    exact e

theorem sampled (j : ℕ) (hj : j ≤ U.ncard) :
    angle P ω j = (P.charts P.first).d *
      ray (driver P.toPlan ω (time P.toPlan ω j)) := by
  have e := at_clock P ω 0 j (U.ncard-j)
  rw [zero_add,Nat.add_sub_of_le hj] at e
  exact e

end ChartPlan
#print axioms ChartPlan.sampled

end
end KiwiLean.R404.Triangular.Drive
