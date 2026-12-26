import KiwiLean.R406.SchottkySlope

/-! Cancel the two endpoint singularities on the unit circle before applying the maximum principle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


theorem weight_boundary {z : ℂ} (e : ‖z‖ = 1) : ‖z^2-1‖ = 2*|z.im| := by
  have a : z^2-1 = z * (z - (starRingEnd ℂ) z) := by
    rw [mul_sub,←pow_two,mul_conj,normSq_eq_norm_sq,e]
    norm_num
  have b : z - (starRingEnd ℂ) z = ↑(2*z.im) * I := by
    apply Complex.ext <;> simp [two_mul]
  rw [a,b,norm_mul,e,one_mul,norm_mul,norm_I,mul_one,norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

def expense (n : ℕ) := 6 * Real.exp (price 1 2) * toll * 2^(n+1)

theorem expense_pos (n : ℕ) : 0 < expense n := by unfold expense toll; positivity
theorem posts_pos (g : ℂ → ℂ) : 0 < posts g := by unfold posts size; positivity

theorem Cut.circle {g : ℂ → ℂ} (h : Cut g) {n : ℕ} (p : fee ≤ 2^n)
    {z : ℂ} (e : ‖z‖ = 1) :
    ‖deriv g z * (z^2-1)^(n+1)‖ ≤ expense n * posts g := by
  rw [norm_mul,norm_pow,weight_boundary e]
  rcases (abs_nonneg z.im).eq_or_lt with q|q
  · rw [←q,mul_zero,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    exact (mul_pos (expense_pos _) (posts_pos _)).le
  have a := h.slope e.le q
  have b := h.dyadic p ((abs_re_le_norm z).trans e.le) q ((abs_im_le_norm z).trans e.le)
  calc
    _ = ‖deriv g z‖ * |z.im| * |z.im|^n * 2^(n+1) := by rw [mul_pow,pow_succ |z.im|];ring
    _ ≤ 6 * Real.exp (price 1 2) * (size (g z) * |z.im|^n) * 2^(n+1) := by
      rw [←mul_assoc (6 * Real.exp _)]
      gcongr
    _ ≤ 6 * Real.exp (price 1 2) * (toll * posts g) * 2^(n+1) := by gcongr
    _ = _ := by unfold expense;ring

theorem Cut.interior {g : ℂ → ℂ} (h : Cut g) {n : ℕ} (p : fee ≤ 2^n)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv g z * (z^2-1)^(n+1)‖ ≤ expense n * posts g := by
  have d := h.diff.deriv isOpen_ball
  have H : DifferentiableOn ℂ (fun w : ℂ => deriv g w * (w^2-1)^(n+1)) (ball 0 4) :=
    d.mul (by fun_prop)
  have D := (H.mono (closure_ball_subset_closedBall.trans
    (closedBall_subset_ball (by norm_num : (1:ℝ) < 4)))).diffContOnCl
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball D ?_
    (subset_closure (mem_ball_zero_iff.mpr hz))
  intro w hw
  rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at hw
  exact h.circle p hw

end Schottky
end KiwiLean.R406
