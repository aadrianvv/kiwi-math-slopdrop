import KiwiLean.R398.PeelCrosscut

/-!
# Local chart comparison in both directions

The logarithmic lift gives a uniform relative estimate on the
half-disk and a linear estimate on much smaller disks. Constants
are deliberately independent of any polygonal regularity.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Distortion.LogLift

variable {f : ℂ → ℂ} {b z : ℂ} {d : ℝ} (L : LogLift f b z d)

theorem local_change (dp : 0 < d) {y : ℂ} (near : dist y z ≤ d/2) :
    ‖L.g y-L.g z‖ ≤ 2048/d * dist y z := by
  have sub : closedBall z (d/2) ⊆ ball z d :=
    closedBall_subset_ball (by linarith only [dp])
  have reg (w : ℂ) (hw : w ∈ closedBall z (d/2)) : DifferentiableAt ℂ L.g w :=
    (L.slope w (sub hw)).differentiableAt
  have bound (w : ℂ) (hw : w ∈ closedBall z (d/2)) : ‖deriv L.g w‖ ≤ 2048/d := by
    have le := L.local_bound (show 0 < d/2 by positivity)
      (ball_subset_ball' (x := w) (by linarith only [mem_closedBall.mp hw]))
    rw [le_div_iff₀ dp]
    linarith only [le]
  rw [dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le reg bound
    (mem_closedBall_self (by positivity)) (mem_closedBall.mpr near)

include L

theorem half (dp : 0 < d) {y : ℂ} (near : dist y z ≤ d/2) :
    dist (f y) b ≤ exp 1024 * dist (f z) b := by
  have hy : y ∈ ball z d := mem_ball.mpr (by linarith only [near,dp])
  have le : ‖L.g y-L.g z‖ ≤ 1024 := by
    refine (L.local_change dp near).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    linarith only [near]
  rw [dist_eq_norm,dist_eq_norm,← L.value _ hy,← L.value _ (mem_ball_self dp),
    Complex.norm_exp,Complex.norm_exp,← exp_add,exp_le_exp]
  have cmp := (Complex.re_le_norm _).trans le
  rw [Complex.sub_re] at cmp
  linarith only [cmp]

theorem relative (dp : 0 < d) {y : ℂ} (near : dist y z ≤ d/2048) :
    dist (f y) (f z) ≤ (4096/d * dist y z) * dist (f z) b := by
  have hy : y ∈ ball z d := mem_ball.mpr (by linarith only [near,dp])
  have le := L.local_change dp (show dist y z ≤ d/2 by linarith only [near,dp])
  have one : ‖L.g y-L.g z‖ ≤ 1 := by
    refine le.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    linarith only [near]
  have eq : f y-f z = (Complex.exp (L.g y-L.g z)-1)*(f z-b) := by
    rw [← L.value _ (mem_ball_self dp),sub_mul,one_mul,← Complex.exp_add,sub_add_cancel,
      L.value _ hy,L.value _ (mem_ball_self dp)]
    ring
  rw [dist_eq_norm,eq,norm_mul,← dist_eq_norm (f z) b]
  exact mul_le_mul_of_nonneg_right
    (by rw [show 4096/d * dist y z = 2*(2048/d*dist y z) by ring]
        linarith only [le,Complex.norm_exp_sub_one_le one]) dist_nonneg

end Distortion.LogLift

def clearance (V : Set Site) (z : ℂ) := Metric.infDist z (tileRegion V)ᶜ

theorem clearance_ball (V : Set Site) (z : ℂ) : ball z (clearance V z) ⊆ tileRegion V :=
  Metric.ball_infDist_compl_subset

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

include D in
theorem nearest_outside (z : ℂ) :
    ∃ b ∉ tileRegion V, clearance V z = dist z b :=
  (show IsOpen (tileRegion V) from isOpen_interior).isClosed_compl.exists_infDist_eq_dist
    ⟨D.map 1,D.boundary norm_one⟩ z

theorem clearance_lower {z : ℂ} (hz : z ∈ tileRegion V) :
    radius V / 1024 * D.depth z ^ (1024:ℝ) ≤ clearance V z := by
  obtain ⟨b,hb,eq⟩ := D.nearest_outside z
  rw [eq,dist_comm]
  exact le_of_not_gt fun lt => hb (D.lower_ball hz (mem_ball.mpr lt))

include D in
theorem clearance_pos {z : ℂ} (hz : z ∈ tileRegion V) : 0 < clearance V z :=
  (mul_pos (div_pos D.pos (by norm_num)) (rpow_pos_of_pos (D.depth_pos hz) _)).trans_le
    (D.clearance_lower hz)

theorem project_half {b z y : ℂ} (unit : ‖b‖ = 1) (hz : z ∈ tileRegion V)
    (near : dist y z ≤ clearance V z / 2) :
    dist (D.project y) b ≤ exp 1024 * dist (D.project z) b := by
  have dp := D.clearance_pos hz
  have sub := clearance_ball V z
  obtain ⟨L⟩ := Distortion.lift (b := b) dp (D.back.1.mono sub)
    (D.right.injOn.mono (sub.trans subset_closure))
    (fun w hw eq => by
      have inside := D.onto (sub hw)
      rw [mem_ball,dist_zero_right,eq,unit] at inside
      exact inside.false)
  exact L.half dp near

theorem map_relative {u v : ℂ} {d : ℝ} (dp : 0 < d)
    (deep : ‖u‖ + d ≤ 1) (near : dist v u ≤ d/2048) :
    dist (D.map v) (D.map u) ≤ (4096/d * dist v u) * clearance V (D.map u) := by
  obtain ⟨b,hb,eq⟩ := D.nearest_outside (D.map u)
  have sub : ball u d ⊆ ball 0 1 := ball_subset_ball'
    (by rw [dist_zero_right,add_comm];exact deep)
  obtain ⟨L⟩ := Distortion.lift (b := b) dp (D.regular.1.mono sub)
    (D.left.injOn.mono (sub.trans ball_subset_closedBall))
    (fun w hw eq => hb (eq ▸ D.into (sub hw)))
  rw [eq]
  exact L.relative dp near

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
