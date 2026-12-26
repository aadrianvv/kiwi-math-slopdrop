import KiwiLean.R406.SchottkyCut

/-! The two interior reference points control the logarithm on closed rectangles away from the exceptional line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


def anchor (t : ℝ) : ℂ := ↑t * I

@[simp] theorem anchor_im (t : ℝ) : (anchor t).im = t := by simp [anchor]
@[simp] theorem anchor_re (t : ℝ) : (anchor t).re = 0 := by simp [anchor]
@[simp] theorem anchor_norm (t : ℝ) : ‖anchor t‖ = |t| := by simp [anchor]

def posts (g : ℂ → ℂ) := size (g (anchor (3/2))) + size (g (anchor (-3/2)))
def toll := 1 + 3*Real.exp (price (29/20) (3/2))

theorem Cut.anchor_bound {g : ℂ → ℂ} (h : Cut g) {z : ℂ}
    (x : |z.re| ≤ 1) (y : 1/2 ≤ |z.im|) (v : |z.im| ≤ 1) :
    size (g z) ≤ toll * posts g := by
  obtain ⟨t,ta,tb,tc⟩ : ∃ t : ℝ, |t| = 3/2 ∧ |z.im-t| ≤ 1 ∧ size (g (anchor t)) ≤ posts g := by
    have l (w : ℂ) : 0 ≤ size w := by unfold size;positivity
    rcases le_abs.mp y with a|a
    · refine ⟨3/2, by norm_num,abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp v).2]⟩,
        le_add_of_nonneg_right (l _)⟩
    · refine ⟨-3/2, by norm_num,abs_le.mpr ⟨by linarith [(abs_le.mp v).1], by linarith⟩,
        le_add_of_nonneg_left (l _)⟩
  have b : ‖z-anchor t‖ ≤ 29/20 := by
    have d : ‖z-anchor t‖ ^ 2 ≤ 2 := by
      rw [←normSq_eq_norm_sq,normSq_apply,sub_re,anchor_re,sub_zero,sub_im,anchor_im]
      nlinarith [sq_le_sq.mpr (x.trans (le_abs_self _)),
        sq_le_sq.mpr (tb.trans (le_abs_self _))]
    nlinarith
  have a := h.compare (by norm_num : (0:ℝ) < 29/20) (by rw [anchor_im,ta];norm_num)
    (by rw [anchor_norm,anchor_im,ta];norm_num) b
  rw [anchor_im,ta] at a
  exact a.trans (mul_le_mul_of_nonneg_left tc (by positivity))

end Schottky
end KiwiLean.R406
