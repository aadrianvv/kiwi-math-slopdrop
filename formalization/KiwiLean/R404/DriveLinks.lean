import KiwiLean.R404.DriveSite
import KiwiLean.R404.DriveRoute

/-! Clock, containment and angular phase telescope along a charted
route. All positions are expressed in the original angular frame. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {ι : Type} {X : ι → Frame} {M : ∀ i, Pointed (X i).sites}
    {u : ℝ} {i j : ι} {w : ℝ} (R : Route X M u i j w)

include R in
theorem Route.angle : (M j).d = (M i).d * ray w := by
  induction R with
  | start => simp [ray_exp]
  | @move l k v _ _ _ _ ih =>
    rw [ray_add,← mul_assoc,← ih]
    exact ((M l).turn (M k)).symm

include R in
theorem Route.sub : (X j).sites ⊆ (X i).sites := by
  induction R with
  | start => exact Subset.rfl
  | move _ _ zoom ih => exact zoom.toExchange.sub.trans ih

include R in
theorem Route.elapsed : 0 ≤ dt (X i).state (X j).state := by
  induction R with
  | start => exact sub_nonneg.mpr le_rfl
  | move _ _ zoom ih =>
    have p := duration zoom.transition
    unfold dt at *
    linarith

include R in
theorem Route.speed {c z : ℂ} {a d : ℝ} (unit : ‖c‖ = 1)
    (tip : (M i).d = c*ray a) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (fine : 2*u ≤ d) (up : 0 ≤ u) :
    ‖frame (M i) (M j) c z - z‖ ≤ 8/d*dt (X i).state (X j).state := by
  have zl : ‖z‖ < 1 := by linarith
  induction R generalizing z with
  | start => simp [frame_id (M i) unit zl,dt]
  | @move l k v _ r _ zoom ih =>
    have eq : (M l).d = c*ray (a+v) := by rw [r.angle,tip,ray_add,mul_assoc]
    have w := frame_contract (M l) (M k) unit zl zoom.toExchange.sub
    rw [← frame_link (M i) (M l) (M k) unit zl zoom.toExchange.sub]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (frame (M l) (M k) c z) _).trans
    have bw := band.trans (sub_le_sub_left w 1)
    exact (add_le_add (ih bw (w.trans_lt zl))
      (frame_speed zoom eq dp band fine up)).trans_eq (by unfold dt;ring)

#print axioms Route.speed

end
end KiwiLean.R404.Triangular.Drive
