import KiwiLean.R404.DriveArcLarge
import KiwiLean.R404.DriveTracking

/-! The angular correction for the second endpoint uses the
same occupation charge as the original driver. Near the singularity
the full angle is no greater than the auxiliary angle. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace TrackArc
open ChartPlan
variable {U : Set Site} {ε K A M b p : ℝ} {P : ChartPlan U ε K A M b}
    (T : TrackArc P p) (ω : Config)

def angle (j : ℕ) := (T.mark (P.stage j ω)).angle
def correction (j : ℕ) := T.angle ω j - ChartPlan.start P ω j

theorem carry_stage (j : ℕ) :
    Carries (T.mark (P.stage j ω)) (T.mark (P.stage (j+1) ω)) ω
      (mesh ε) (ChartPlan.turn P ω j) (inc P ω j) := by
  unfold inc clock time
  rw [P.toPlan.step]
  exact T.carry _ _

theorem angular_step (ep : 0 < ε) (tiny : mesh ε ≤ 1/100) (kp : 3072 ≤ K)
    (ap : 384 ≤ A) (thin : 2*K*mesh ε ≤ 1/3)
    {j : ℕ} (hj : j < U.ncard)
    (gap : 40*mesh ε ≤ 2*π-T.angle ω j) :
    AngularStep (mesh ε) K A (T.angle ω j) (inc P ω j)
      (T.correction ω (j+1)-T.correction ω j) (fee P ω j) := by
  have up := mesh_pos ep
  have one : 1 ≤ K := by linarith
  have wide : 40*mesh ε ≤ (T.mark (P.stage j ω)).width := by
    rwa [angle,Mark.angle,sub_sub_cancel] at gap
  have path := ((T.carry_stage ω j) wide).2
  obtain ⟨pos,short⟩ := duration_bounds P ω j
  have xp := (T.mark (P.stage j ω)).range.1
  have far : 32*mesh ε ≤ 2*π-T.angle ω j := by linarith
  have step := path.motion up tiny short xp far
  have eq : T.correction ω (j+1)-T.correction ω j =
      T.angle ω (j+1)-ChartPlan.turn P ω j-T.angle ω j := by
    rw [correction,correction,sub_sub_sub_comm,start_step P ω j hj]
    ring
  rw [eq]
  refine ⟨pos,step.trans (by linarith only [mul_le_mul_of_nonneg_right kp up.le,up]),
    ?_,?_,fee_nonneg P ω ep one j⟩
  · intro high
    have le : 32*mesh ε ≤ distEnd (T.angle ω j) :=
      le_min (by linarith only [high,mul_le_mul_of_nonneg_right kp up.le,up]) far
    exact (path.far up le le_rfl short).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ap up.le) pos)
  intro low
  exact ⟨sub_nonneg.mpr (path.left up tiny short (low.trans thin)),
    fee_bound P ω ep one hj ((T.order _).trans low)⟩

#print axioms angular_step

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive
