import KiwiLean.R404.DriveRootRadius

/-! An interior inverse estimate which is uniform also in the translated
root and the chosen angular origin. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit
namespace Rhombus
open Square Recenter

namespace Observer

variable {k n : ℕ} {x : Site}

variable {V : Set Site}

def pull (F : Pointed V) (w : ℂ) := F.map (F.d*w)

theorem pull_into (F : Pointed V) : MapsTo (pull F) (ball 0 1) (tileRegion V) :=
  F.into.comp F.rotate

theorem pull_diff (F : Pointed V) : DifferentiableOn ℂ (pull F) (ball 0 1) :=
  F.regular.1.comp (differentiableOn_id.const_mul _) F.rotate

theorem pull_zero (F : Pointed V) : pull F 0 = 0 := by rw [pull,mul_zero,F.zero]

theorem pull_back (F : Pointed V) {z : ℂ} (hz : z ∈ tileRegion V) :
    pull F (F.relative z) = z := by
  rw [pull,Pointed.relative,mul_inv_cancel_left₀ F.nz,F.right (subset_closure hz)]

theorem pull_out (F : Pointed V) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    F.relative (pull F w) = w := by
  rw [pull,Pointed.relative,F.left (ball_subset_closedBall (F.rotate hw)),inv_mul_cancel_left₀ F.nz]

theorem pull_control {c : Site} (F : Pointed (shift (sites n) c))
    (big : 1 ≤ n) {d a : ℝ} (dp : 0 < d) {z : ℂ} (mem : z ∈ tileRegion (shift (sites n) c))
    (inner : ‖F.relative z‖ ≤ 1 - d)
    {w : ℂ} (near : dist w (F.relative z) < min d (a*d/6)) :
    w ∈ ball (0:ℂ) 1 ∧ dist (pull F w) z < a*n := by
  let v := F.relative z
  have sub : ball v d ⊆ ball (0:ℂ) 1 := by
    intro x h
    have le : dist v 0 ≤ 1-d := by rw [dist_zero_right];exact inner
    exact mem_ball.mpr ((dist_triangle x v 0).trans_lt (by linarith only [le,mem_ball.mp h]))
  have size {x : ℂ} (hx : x ∈ ball v d) : ‖center c + pull F x‖ ≤ 3*n :=
    norm_small big (shift_tiles.mp (pull_into F (sub hx)))
  have maps : MapsTo (pull F) (ball v d) (closedBall (pull F v) (6*n)) := by
    intro x hx
    apply mem_closedBall.mpr
    rw [← dist_add_left (center c)]
    apply (dist_triangle _ 0 _).trans
    rw [dist_zero_right,dist_zero_left]
    linarith only [size hx,size (mem_ball_self dp)]
  have wn : w ∈ ball v d := mem_ball.mpr (lt_min_iff.mp near).1
  have le := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((pull_diff F).mono sub) maps wn
  rw [show pull F v = z from pull_back F mem] at le
  have np : (0:ℝ) < n := by exact_mod_cast big
  refine ⟨sub wn,le.trans_lt ?_⟩
  have close : dist w v < a*d/6 := (lt_min_iff.mp near).2
  rw [div_mul_eq_mul_div,div_lt_iff₀ dp]
  linarith only [mul_lt_mul_of_pos_right close np]

#print axioms pull_control

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
