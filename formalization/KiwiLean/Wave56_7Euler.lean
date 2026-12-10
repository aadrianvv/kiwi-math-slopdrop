module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The Eulerian differential recurrence at a separating root. -/

@[expose] public section
namespace KiwiLean.Wave56_7
open Polynomial Finset

noncomputable def eulerStep (P : ℝ[X]) : ℝ[X] :=
  (X^2-1) * P.derivative + C 2 * X * P

private theorem jets (s : Finset ℝ) (r : ℝ) (h : r ∉ s) :
    let P : ℝ[X] := ∏ a ∈ s, (X-C a)
    let L := ∑ a ∈ s, (r-a)⁻¹
    let S := ∑ a ∈ s, ((r-a)⁻¹)^2
    P.derivative.eval r = P.eval r * L ∧
      P.derivative.derivative.eval r = P.eval r * (L^2-S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hr := sub_ne_zero.mpr (show r ≠ a by intro hh; subst a; exact h (mem_insert_self ..))
    obtain ⟨h1,h2⟩ := ih (fun hr => h (mem_insert_of_mem hr))
    simp only [prod_insert ha, sum_insert ha, derivative_mul, derivative_add, derivative_X_sub_C,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    rw [h2,h1]
    constructor <;> field_simp
    ring

/-- The ratio of the next Eulerian polynomial to the signed denominator, at
a zero of the intervening Eulerian polynomial, is explicitly positive. -/
theorem eulerStep_ratio (s : Finset ℝ) (c r : ℝ) (hc : c ≠ 0) (hr : r ∉ s)
    (hD : 1-r^2 ≠ 0)
    (P : ℝ[X]) (hP : P = C c * ∏ a ∈ s, (X-C a))
    (hz : (eulerStep P).eval r = 0) :
    (eulerStep (eulerStep P)).eval r / ((r^2-1)*P.eval r) =
      (1-r^2)*(∑ a ∈ s, ((r-a)⁻¹)^2) + 2 + 4*r^2/(1-r^2) := by
  classical
  let T : ℝ[X] := ∏ a ∈ s, (X-C a)
  let L := ∑ a ∈ s, (r-a)⁻¹
  let S := ∑ a ∈ s, ((r-a)⁻¹)^2
  obtain ⟨h1,h2⟩ := jets s r hr
  change T.derivative.eval r = T.eval r * L at h1
  change T.derivative.derivative.eval r = T.eval r * (L^2-S) at h2
  have hT : T.eval r ≠ 0 := by
    simp only [T, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact sub_ne_zero.mpr (fun hh => hr (hh ▸ ha))
  have hDen : r^2-1 ≠ 0 := by intro h; apply hD; linarith
  change P = C c * T at hP
  subst P
  simp only [eulerStep, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_pow, eval_one, h1] at hz
  have hL : (r^2-1)*L = -2*r := by
    apply (mul_left_cancel₀ (mul_ne_zero hc hT))
    linarith only [show c*T.eval r*((r^2-1)*L) + c*T.eval r*(2*r) = 0 by
      convert hz using 1; ring, show c*T.eval r*(-2*r) = -(c*T.eval r*(2*r)) by ring]
  simp only [eulerStep, derivative_add, derivative_mul, derivative_sub, derivative_X_pow,
    derivative_X, derivative_one, derivative_C, Nat.cast_ofNat, zero_mul, zero_add,
    sub_zero, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, h2,h1]
  change _ = (1-r^2)*S+2+4*r^2/(1-r^2)
  rw [show L = -2*r/(r^2-1) by apply (eq_div_iff hDen).mpr; linarith [mul_comm L (r^2-1),hL]]
  field_simp
  ring

#print axioms eulerStep_ratio
end KiwiLean.Wave56_7
