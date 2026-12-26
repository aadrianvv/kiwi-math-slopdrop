import KiwiLean.R406.SchottkyLift
import KiwiLean.R406.SchottkyOsc

/-! Distortion for an integer-omitting holomorphic map between the center and any point in a smaller disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

theorem cosh_dist {z w : ℂ} {B : ℝ} (h : ‖z-w‖ ≤ B) :
    ‖cosh z‖ ≤ Real.exp B * (2 * ‖cosh w‖ + 1) := by
  have a : |z.re| ≤ B + |w.re| := by
    have d := (abs_re_le_norm (z-w)).trans h
    rw [sub_re] at d
    linarith [abs_sub_abs_le_abs_sub z.re w.re]
  refine (cosh_bounds z).1.trans ((Real.exp_le_exp.mpr a).trans ?_)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (cosh_bounds w).2 (Real.exp_pos _).le

theorem integer_dist {g : ℂ → ℂ} {r R : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ g (ball 0 R))
    (miss : ∀ z ∈ ball (0:ℂ) R, ∀ k : ℤ, g z ≠ k)
    {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℤ) :
    ‖g z - n‖ ≤ Real.exp (price r R) * (2 * ‖g 0 - n‖ + 1) ∧
    ‖g 0 - n‖ ≤ Real.exp (price r R) * (2 * ‖g z - n‖ + 1) := by
  have p := rp.trans rr
  have no (x) (hx : x ∈ ball (0:ℂ) R) (k : ℤ) : g x - n ≠ k := by
    intro e
    exact miss x hx (k+n) (by rw [Int.cast_add,←e,sub_add_cancel])
  obtain ⟨H,dH,eH⟩ := disk_cosh p (df.sub_const n) no
  have osc := oscillation rp rr dH (fun x hx k => by rw [eH x hx];exact no x hx k) hz
  have e0 : cosh (H 0) = g 0 - n := eH 0 (mem_ball_self p)
  have ez : cosh (H z) = g z - n := eH z (mem_ball_zero_iff.mpr (hz.trans_lt rr))
  rw [←ez,←e0]
  exact ⟨cosh_dist osc,cosh_dist (by rwa [norm_sub_rev])⟩

end Schottky
end KiwiLean.R406
