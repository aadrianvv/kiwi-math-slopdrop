import KiwiLean.R406.FactorBound
import Mathlib.Tactic.LinearCombination

/-! A quantitative disk image estimate at a point where the derivative is within a factor two of its local maximum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

theorem disk_lower {f : ℂ → ℂ} {a z : ℂ} {r : ℝ} (rp : 0 < r)
    (d : DifferentiableOn ℂ f (ball a r)) (bd : ∀ w ∈ ball a r, ‖deriv f w‖ ≤ 2 * ‖deriv f a‖)
    (hz : z ∈ closedBall a (r/8)) :
    ‖deriv f a‖ / 2 * ‖z-a‖ ≤ ‖f z - f a‖ := by
  let D := deriv f a
  let g := fun w => f w - D * w
  have sm : closedBall a (r/8) ⊆ ball a r := closedBall_subset_ball (by linarith)
  have dg (w) (h : w ∈ closedBall a (r/8)) : HasDerivAt g (deriv f w - D) w :=
    (d.differentiableAt (isOpen_ball.mem_nhds (sm h))).hasDerivAt.sub
      ((hasDerivAt_id' w).const_mul D |>.congr_deriv (by rw [mul_one]))
  have hmap : MapsTo (deriv f) (ball a r) (closedBall (deriv f a) (3*‖D‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    unfold D
    linarith [norm_sub_le (deriv f w) (deriv f a),bd w hw]
  have close (w) (h : w ∈ closedBall a (r/8)) : ‖deriv g w‖ ≤ ‖D‖/2 := by
    rw [(dg w h).deriv,←dist_eq_norm]
    refine (dist_le_div_mul_dist_of_mapsTo_ball (d.deriv isOpen_ball) hmap (sm h)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mem_closedBall.mp h) (by positivity : 0 ≤ 3*‖D‖/r)).trans ?_
    field_simp
    linarith [norm_nonneg D]
  have h := (convex_closedBall a (r/8)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (dg w hw).differentiableAt) close (mem_closedBall_self (by positivity)) hz
  have B := norm_sub_le (f z - f a) (g z - g a)
  rw [show f z - f a - (g z - g a) = D * (z-a) by unfold g;ring,norm_mul] at B
  change ‖D‖ / 2 * ‖z-a‖ ≤ _
  linarith

end Schottky
end KiwiLean.R406
