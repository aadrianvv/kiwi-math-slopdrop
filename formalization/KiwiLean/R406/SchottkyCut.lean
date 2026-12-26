import KiwiLean.R406.SchottkyDirection

/-! On either side of an exceptional line, an integer-omitting map has at most polynomial growth towards the line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


/-- The exceptional line itself may contain arbitrary integer values. -/
structure Cut (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g (ball 0 4)
  miss : ∀ z ∈ ball (0:ℂ) 4, z.im ≠ 0 → ∀ k : ℤ, g z ≠ k

def size (z : ℂ) := 1 + |z.im|

namespace Cut
variable {g : ℂ → ℂ} (h : Cut g)
include h

theorem travel {z u : ℂ} {r : ℝ} (rp : 0 < r) (rr : r < |z.im|)
    (sz : ‖z‖ + |z.im| ≤ 4) (hu : ‖u‖ ≤ r) (k : ℤ) :
    ‖g (z+u) - k‖ ≤ Real.exp (price r |z.im|) * (2 * ‖g z - k‖ + 1) := by
  let f : ℂ → ℂ := fun v => z+v
  have m : MapsTo f (ball 0 |z.im|) (ball 0 4) := by
    intro w hw
    exact mem_ball_zero_iff.mpr ((norm_add_le z w).trans_lt
      (by linarith [mem_ball_zero_iff.mp hw]))
  have N (w : ℂ) (hw : w ∈ ball (0:ℂ) |z.im|) : (f w).im ≠ 0 := by
    intro eq
    change z.im + w.im = 0 at eq
    have le := (abs_im_le_norm w).trans_lt (mem_ball_zero_iff.mp hw)
    rw [show w.im = -z.im by linarith,abs_neg] at le
    exact lt_irrefl _ le
  have d : DifferentiableOn ℂ f (ball 0 |z.im|) := by unfold f;fun_prop
  simpa only [Function.comp_apply,f,add_zero] using
    (integer_dist rp rr (h.diff.comp d m) (fun w hw => h.miss _ (m hw) (N w hw)) hu k).1

theorem compare {z w : ℂ} {r : ℝ} (rp : 0 < r) (rr : r < |z.im|)
    (sz : ‖z‖ + |z.im| ≤ 4) (hw : ‖w-z‖ ≤ r) :
    size (g w) ≤ (1+3*Real.exp (price r |z.im|)) * size (g z) := by
  obtain ⟨k,bk⟩ := closest (g z)
  have a := h.travel rp rr sz hw k
  rw [add_sub_cancel] at a
  have b := abs_im_le_norm (g w-k)
  rw [sub_im,intCast_im,sub_zero] at b
  unfold size
  have u := Real.exp_pos (price r |z.im|)
  nlinarith [abs_nonneg (g z).im,mul_nonneg u.le (abs_nonneg (g z).im)]

end Cut
end Schottky
end KiwiLean.R406
