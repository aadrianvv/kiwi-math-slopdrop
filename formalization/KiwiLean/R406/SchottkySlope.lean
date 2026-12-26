import KiwiLean.R406.SchottkyDyadic

/-! Cauchy's estimate on the disk of half the distance to the cut costs one more power. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


theorem Cut.slope {g : ℂ → ℂ} (h : Cut g) {z : ℂ} (sz : ‖z‖ ≤ 1) (p : 0 < |z.im|) :
    ‖deriv g z‖ * |z.im| ≤ 6 * Real.exp (price 1 2) * size (g z) := by
  obtain ⟨k,bk⟩ := closest (g z)
  have im := (abs_im_le_norm z).trans sz
  have r := half_pos p
  have inc : closedBall z (|z.im|/2) ⊆ ball (0:ℂ) 4 := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball]
    linarith [dist_triangle w z 0,dist_zero_right z]
  have C : DiffContOnCl ℂ (fun w => g w - k) (ball z (|z.im|/2)) :=
    ((h.diff.sub_const k).mono (closure_ball_subset_closedBall.trans inc)).diffContOnCl
  let D := Real.exp (price 1 2)
  have ub (w : ℂ) (hw : w ∈ sphere z (|z.im|/2)) : ‖g w - k‖ ≤ D * (2 * ‖g z - k‖ + 1) := by
    rw [mem_sphere,dist_eq_norm] at hw
    have e : price (|z.im|/2) |z.im| = price 1 2 := by
      simpa only [show 2*(|z.im|/2) = |z.im| by ring] using half_price r
    have b := h.travel r (half_lt_self p) (by linarith) hw.le k
    rwa [add_sub_cancel,e] at b
  have b := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le r C ub
  rw [deriv_sub_const,le_div_iff₀ r] at b
  change _ ≤ 6 * D * _
  have dp : 0 < D := Real.exp_pos _
  unfold size
  nlinarith [mul_nonneg dp.le (abs_nonneg (g z).im)]

end Schottky
end KiwiLean.R406
