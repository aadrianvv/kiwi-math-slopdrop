import KiwiLean.R404.RingNormalizedGrowth
import KiwiLean.R404.RingHolomorphicLip
/-! # Diameter-free bi-Lipschitz estimates for the actual normalized charts -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem normalized_upper {V : Set Site} (D : DiskMap V) {r q : ℝ} (rq : r < q) (q1 : q < 1)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist (normalizedMap D y) (normalizedMap D x) * (q-r) ≤ 2*coreBound q*dist y x := by
  have room : ball x (q-r) ⊆ ball (0:ℂ) q := ball_subset_ball' (by rw [dist_zero_right]; linarith only [hx])
  apply room_lipschitz (sub_pos.mpr rq) _ _ room (mem_ball_zero_iff.mpr (hy.trans_lt rq))
  · exact (D.regular.1.div_const _).mono (ball_subset_ball q1.le)
  · intro z hz
    exact normalized_bound D q1 (mem_ball_zero_iff.mp hz).le

theorem normalized_lower {V : Set Site} (D : DiskMap V) {r : ℝ} (r1 : r < 1)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist y x * coreDepth r ≤ 2 * dist (normalizedMap D y) (normalizedMap D x) := by
  have xb := mem_ball_zero_iff.mpr (hx.trans_lt r1)
  have yb := mem_ball_zero_iff.mpr (hy.trans_lt r1)
  have lower := D.clearance_lower (D.into xb)
  rw [DiskMap.depth,D.left (ball_subset_closedBall xb)] at lower
  apply scale_lower D.pos dist_nonneg (depth_at D.pos r1 hx lower)
  have cmp := room_lipschitz (B:=1) (D.clearance_pos (D.into xb)) D.back.1
    (fun z hz => (mem_ball_zero_iff.mp (D.onto hz)).le) (clearance_ball V (D.map x)) (D.into yb)
  simpa only [D.left (ball_subset_closedBall xb),D.left (ball_subset_closedBall yb),mul_one] using cmp

#print axioms normalized_upper
#print axioms normalized_lower
end KiwiLean.R404.RingTransfer
