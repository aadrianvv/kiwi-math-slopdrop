import KiwiLean.R406.SchottkyWeight

/-! The weighted derivative estimate propagates the height bound across the exceptional line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


def rate (n : ℕ) := expense n / (1/2 : ℝ)^(n+1)

theorem rate_pos (n : ℕ) : 0 < rate n :=
  div_pos (expense_pos _) (by positivity)

theorem Cut.inner_slope {g : ℂ → ℂ} (h : Cut g) {n : ℕ} (p : fee ≤ 2^n)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖deriv g z‖ ≤ rate n * posts g := by
  have b : 1/2 ≤ ‖z^2-1‖ := by
    have d := norm_sub_norm_le (1:ℂ) (z^2)
    rw [norm_one,norm_pow,norm_sub_rev] at d
    nlinarith [norm_nonneg z]
  have a := h.interior p (z:=z) (by linarith)
  rw [norm_mul,norm_pow] at a
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) b _) (norm_nonneg _)).trans a

theorem Cut.bridge {g : ℂ → ℂ} (h : Cut g) {n : ℕ} (p : fee ≤ 2^n)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    size (g z) ≤ (toll + rate n) * posts g := by
  let w := anchor (1/2)
  have sw : ‖w‖ ≤ 1/2 := by simp [w]
  have b := h.anchor_bound (z:=w) (by simp [w]) (by simp [w]) (by simp [w]; norm_num)
  have c := (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => h.diff.differentiableAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 4) hu)))
    (fun _ hu => h.inner_slope p (mem_closedBall_zero_iff.mp hu))
    (mem_closedBall_zero_iff.mpr sw) (mem_closedBall_zero_iff.mpr hz)
  have l := c.trans (mul_le_of_le_one_right (mul_pos (rate_pos _) (posts_pos _)).le
    ((norm_sub_le _ _).trans (by linarith)))
  have a := (abs_im_le_norm _).trans l
  rw [sub_im] at a
  unfold size at b ⊢
  rw [add_mul]
  linarith [abs_sub_abs_le_abs_sub (g z).im (g w).im]

#print axioms Cut.bridge
end Schottky
end KiwiLean.R406
