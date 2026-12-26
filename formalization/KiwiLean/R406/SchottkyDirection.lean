import KiwiLean.R406.SchottkyStripGrowth
import KiwiLean.R406.AngleBasics

/-! In logarithmic coordinates the complementary sector contains no preimages of either marked value. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

open Scaling

theorem same_direction {u v t r : ℝ} (tp : 0 ≤ t) (rp : 0 < r)
    (e : rot u * r = rot v * t) : rot u = rot v := by
  have n := congrArg (fun z : ℂ => ‖z‖) e
  simp only [norm_mul,norm_rot,norm_real,Real.norm_eq_abs,abs_of_pos rp,abs_of_nonneg tp,
    one_mul] at n
  subst t
  exact mul_right_cancel₀ (ofReal_ne_zero.mpr rp.ne') e

theorem rot_strict {u v : ℝ} (lo : -Real.pi < u) (hi : u < Real.pi)
    (l : -Real.pi < v) (r : v ≤ Real.pi) (eq : rot u = rot v) : u = v := by
  unfold rot at eq
  have b := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := u*I) (y := v*I)
    (by simpa using lo) (by simpa using hi.le) (by simpa using l) (by simpa using r) eq
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero b)

theorem neg_direction {z : ℂ} {v t : ℝ} (tp : 0 ≤ t)
    (b : |z.im-v| < Real.pi) : -exp z ≠ rot v * t := by
  intro e
  have q : exp z = rot z.im * (Real.exp z.re : ℂ) := by
    rw [rot,ofReal_exp,←exp_add,add_comm,re_add_im]
  have E : rot (z.im-v) * (Real.exp z.re : ℂ) = rot Real.pi * t := by
    rw [sub_eq_add_neg,rot_add,mul_right_comm,←q,neg_eq_iff_eq_neg.mp e,rot_pi]
    rw [neg_mul,mul_right_comm,←rot_add,add_neg_cancel,rot_zero,one_mul,neg_one_mul]
  have bad := rot_strict (abs_lt.mp b).1 (abs_lt.mp b).2
    (by linarith [Real.pi_pos]) le_rfl (same_direction tp (Real.exp_pos _) E)
  exact (abs_lt.mp b).2.ne bad

end Schottky
end KiwiLean.R406
