import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp

/-! A normalized logarithm on a disk, constructed by integrating the logarithmic derivative. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

theorem disk_log {g : ℂ → ℂ} {R : ℝ} (pos : 0 < R)
    (diff : DifferentiableOn ℂ g (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R, g z = g 0 * exp (L z) := by
  obtain ⟨L,h0,dL⟩ := ((diff.deriv isOpen_ball).div diff ne).isExactOn_ball.with_val_at 0 0
  refine ⟨L,h0,fun z hz => (dL z hz).differentiableAt.differentiableWithinAt,?_⟩
  let q := fun z => g z * exp (-L z)
  have D : ∀ z ∈ ball (0:ℂ) R, HasDerivAt q 0 z := by
    intro z hz
    have d := ((diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (dL z hz).neg.cexp
    convert d using 1
    change 0 = deriv g z * exp (-L z) + g z * (exp (-L z) * -(deriv g z / g z))
    field_simp [ne z hz]
    ring
  intro z hz
  have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) R).isPreconnected
    (show DifferentiableOn ℂ q (ball 0 R) from
      fun x hx => (D x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (D x hx).deriv) hz (mem_ball_self pos)
  simpa [q, h0, exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_ne_zero _)] using eq

end KiwiLean.R406
