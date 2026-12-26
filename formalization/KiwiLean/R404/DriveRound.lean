import KiwiLean.R404.DriveDefect
import KiwiLean.R404.DriveLinks

/-! An entire adaptive round follows one reverse radial Loewner step.
The error is summable over any bounded clock horizon. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {ι : Type} {X : ι → Frame} {M : ∀ i, Pointed (X i).sites}
    {u : ℝ} {i j : ι} {w : ℝ} (R : Route X M u i j w)
    {c z : ℂ} {a d : ℝ}

include R in
theorem Route.defect_bound (unit : ‖c‖ = 1)
    (tip : (M i).d = c*ray a) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖frame (M i) (M j) c z - (z - (dt (X i).state (X j).state:ℂ)*velocity a z)‖ ≤
      defect u d (dt (X i).state (X j).state) := by
  have zl : ‖z‖ < 1 := by linarith
  induction R generalizing z with
  | start => simp [frame_id (M i) unit zl,dt,defect]
  | @move l k v _ r early zoom ih =>
    have eq : (M l).d = c*ray (a+v) := by rw [r.angle,tip,ray_add,mul_assoc]
    have w := frame_contract (M l) (M k) unit zl zoom.toExchange.sub
    have bw := band.trans (sub_le_sub_left w 1)
    have clock : dt (X i).state (X k).state =
        dt (X i).state (X l).state + dt (X l).state (X k).state := by unfold dt;ring
    rw [← frame_link (M i) (M l) (M k) unit zl zoom.toExchange.sub,clock]
    exact compose_error dp up r.elapsed (duration zoom.transition)
      band bw early (frame_speed zoom eq dp band fine up)
      (ih bw (w.trans_lt zl)) (frame_euler zoom eq dp band fine up)

include R in
theorem Route.euler (unit : ‖c‖ = 1)
    (tip : (M i).d = c*ray a) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (fine : 2*u ≤ d) (up : 0 ≤ u) (tick : dt (X i).state (X j).state ≤ 2*u^2) :
    ‖frame (M i) (M j) c z - (z - (dt (X i).state (X j).state:ℂ)*velocity a z)‖ ≤
      26*u/d^2 * dt (X i).state (X j).state :=
  (R.defect_bound unit tip dp band fine up).trans
    (Drive.defect_bound dp up R.elapsed fine tick)

#print axioms Route.euler

end
end KiwiLean.R404.Triangular.Drive
