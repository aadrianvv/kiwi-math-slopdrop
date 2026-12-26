import KiwiLean.R404.DriveFees
import KiwiLean.R404.DriveAngularStep

/-! Angular increments minus the true signed driver lifts
obey the one-step estimates with explicit pathwise charges. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem raw_angular {ι : Type} {X : ι → Frame} {i : ι} {U : Set Site}
    {ε K A M b c : ℝ} (D : Decision U X i ε K A M b) (ω : Config)
    (ep : 0 < ε) (kp : 1 ≤ K) (cp : 0 ≤ c)
    (layer : (X i).state.angle ≤ 2*K*mesh ε → dt (X i).state (X (D.dest ω)).state ≤ c) :
    AngularStep (mesh ε) K A (X i).state.angle (dt (X i).state (X (D.dest ω)).state)
      (dx (X i).state (X (D.dest ω)).state - motion D ω) c := by
  cases D with
  | halt =>
    have up := mesh_pos ep
    simp only [Decision.dest,motion,dt,dx,sub_self]
    refine ⟨le_rfl,by rw [abs_zero];positivity,?_,fun _ => ⟨le_rfl,cp⟩,cp⟩
    simp
  | go _ r =>
    let z := (X i).state
    let w := (X (r.dest ω)).state
    have kin : Kinetic z w (r.tip ω) ε K A := r.kinetic ω
    refine ⟨kin.jump.elapsed,?_,?_,fun h => ⟨sub_nonneg.mpr (kin.left h),layer h⟩,cp⟩
    · exact (abs_sub _ _).trans ((add_le_add kin.jump.angle kin.tip).trans_eq
        (add_mul K 2 (mesh ε)).symm)
    intro high
    change |dx z w - r.tip ω - cot (z.angle/2)*dt z w| * _ ≤ _
    rw [sub_right_comm]
    exact kin.shift high

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def lag (j : ℕ) := theta P.toPlan ω j - start P ω j

theorem lag_zero : lag P ω 0 = 0 := by
  rw [lag,real_lift P ω _ (Nat.zero_le _)]
  simp [theta,Plan.stage,P.starts,initial]

theorem lag_control (ep : 0 < ε) (kp : 1 ≤ K) {j : ℕ} (hj : j < U.ncard) :
    AngularStep (mesh ε) K A (theta P.toPlan ω j) (inc P ω j)
      (lag P ω (j+1) - lag P ω j) (fee P ω j) := by
  have layer := fee_bound P ω ep kp hj
  rw [lag,lag,sub_sub_sub_comm,start_step P ω j hj]
  unfold theta inc clock time at layer ⊢
  rw [P.toPlan.step] at layer ⊢
  exact raw_angular (P.rule (P.stage j ω)) ω ep kp (fee_nonneg P ω ep kp j) layer

end ChartPlan
#print axioms ChartPlan.lag_control

end
end KiwiLean.R404.Triangular.Drive
