import KiwiLean.R404.DriveSquareMap
import KiwiLean.R404.DriveReach

/-! Schwarz estimates on a compact subdisk turn a physical
neighborhood of a probe into a definite chart neighborhood. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square

theorem norm_small {n : ℕ} (big : 1 ≤ n) {z : ℂ} (hz : z ∈ tileRegion (sites n)) :
    ‖z‖ ≤ 3*n := by
  obtain ⟨x,hx,hit⟩ := mem_union.mp (interior_subset hz)
  have old := member.mp hx
  simp only [abs_le] at old
  have xsmall : (siteRadius x:ℝ) ≤ n := by
    exact_mod_cast (show siteRadius x ≤ n by unfold siteRadius;omega)
  have tri := dist_triangle z (center x) 0
  rw [dist_zero_right,dist_zero_right,center_norm] at tri
  have one : (1:ℝ) ≤ n := by exact_mod_cast big
  linarith only [tri,tile_bound hit,euclideanRadius_le_lattice x,xsmall,one]

theorem inverse_control {n : ℕ} (big : 1 ≤ n) {d a : ℝ} (dp : 0 < d)
    {z : ℂ} (mem : expand n z ∈ tileRegion (sites n)) (inner : ‖scaled n z‖ ≤ 1 - d)
    {w : ℂ} (near : dist w (scaled n z) < min d (a*d/6)) :
    w ∈ ball (0:ℂ) 1 ∧ dist ((charts n).map w) (expand n z) < a*n := by
  let c := scaled n z
  have sub : ball c d ⊆ ball (0:ℂ) 1 := by
    intro x h
    have le : dist c 0 ≤ 1-d := by rw [dist_zero_right];exact inner
    exact mem_ball.mpr ((dist_triangle x c 0).trans_lt (by linarith only [le,mem_ball.mp h]))
  have inside := sub (mem_ball_self dp)
  have maps : MapsTo (charts n).map (ball c d) (closedBall ((charts n).map c) (6*n)) := by
    intro x hx
    apply mem_closedBall.mpr
    apply (dist_triangle _ 0 _).trans
    rw [dist_zero_right,dist_zero_left]
    linarith only [norm_small big ((charts n).into (sub hx)),
      norm_small big ((charts n).into inside)]
  have wn : w ∈ ball c d := mem_ball.mpr (lt_min_iff.mp near).1
  have le := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((charts n).regular.1.mono sub) maps wn
  have same : (charts n).map c = expand n z := (charts n).right (subset_closure mem)
  rw [same] at le
  have np : (0:ℝ) < n := by exact_mod_cast big
  refine ⟨sub wn,le.trans_lt ?_⟩
  have close : dist w c < a*d/6 := (lt_min_iff.mp near).2
  rw [div_mul_eq_mul_div,div_lt_iff₀ dp]
  linarith only [mul_lt_mul_of_pos_right close np]

#print axioms inverse_control

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
