import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

open Polynomial Filter
open scoped Polynomial Topology
namespace KiwiLean.Wave1_1

/-- Arbitrarily short symmetric intervals around a simple real root have
opposite endpoint signs. -/
theorem simple_root_opposite_signs
    (p : ℝ[X]) (x : ℝ) (hx : p.eval x = 0) (hs : p.derivative.eval x ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ h : ℝ, 0 < h → h < ε → p.eval (x-h) * p.eval (x+h) < 0 := by
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr hx : X-C x ∣ p)
  have hq0 : q.eval x ≠ 0 := by
    rwa [hq, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, eval_add, eval_mul, eval_mul, eval_one, eval_sub, eval_X,
      eval_C, sub_self, zero_mul, add_zero, one_mul] at hs
  have hchoice : (∀ᶠ y in 𝓝 x, q.eval y > 0) ∨
      (∀ᶠ y in 𝓝 x, q.eval y < 0) := by
    rcases lt_or_gt_of_ne hq0 with hn | hp
    · exact Or.inr (q.continuous.continuousAt.eventually_lt continuousAt_const hn)
    · exact Or.inl (ContinuousAt.eventually_lt continuousAt_const q.continuous.continuousAt hp)
  rcases hchoice with hl | hr
  · obtain ⟨ε, he, H⟩ := Metric.eventually_nhds_iff_ball.mp hl
    refine ⟨ε, he, fun h hh he' => ?_⟩
    have hminus : 0 < q.eval (x-h) := H (x-h) (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : x-h-x = -h := by ring
      rw [this, abs_neg, abs_of_pos hh]
      exact he')
    have hplus : 0 < q.eval (x+h) := H (x+h) (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
      exact he')
    rw [hq, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C,
      sub_sub_cancel_left, add_sub_cancel_left]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) hminus)
      (mul_pos hh hplus)
  · obtain ⟨ε, he, H⟩ := Metric.eventually_nhds_iff_ball.mp hr
    refine ⟨ε, he, fun h hh he' => ?_⟩
    have hminus : q.eval (x-h) < 0 := H (x-h) (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : x-h-x = -h := by ring
      rw [this, abs_neg, abs_of_pos hh]
      exact he')
    have hplus : q.eval (x+h) < 0 := H (x+h) (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
      exact he')
    rw [hq, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C,
      sub_sub_cancel_left, add_sub_cancel_left]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos hh) hminus)
      (mul_neg_of_pos_of_neg hh hplus)

#print axioms simple_root_opposite_signs
end KiwiLean.Wave1_1


