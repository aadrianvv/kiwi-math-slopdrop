module

public import KiwiLean.Wave56_7Cayley
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Degree, leading coefficient, symmetry, and endpoint values of the Cayley recurrence. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial

theorem eulerStep_derivative (P : ℝ[X]) :
    eulerStep P = (((X : ℝ[X])^2-1)*P).derivative := by
  rw [eulerStep, derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero]
  norm_num
  ring

private theorem quadratic_natDegree : (((X : ℝ[X])^2)-1).natDegree = 2 := by
  have hlt : (1 : ℝ[X]).natDegree < ((X : ℝ[X])^2).natDegree := by simp
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private theorem quadratic_leadingCoeff : (((X : ℝ[X])^2)-1).leadingCoeff = 1 := by
  norm_num [leadingCoeff, quadratic_natDegree, coeff_sub, coeff_X_pow, coeff_one]

private theorem quadratic_ne_zero : ((X : ℝ[X])^2)-1 ≠ 0 := by
  intro h
  have hdeg := quadratic_natDegree
  rw [h, natDegree_zero] at hdeg
  omega

/-- The Cayley-transformed Eulerian polynomial indexed by `k` has degree `k` and
leading coefficient `(k+1)!`. -/
theorem eulerC_degree_leading (k : ℕ) :
    (eulerC k).natDegree = k ∧ (eulerC k).leadingCoeff = ((k+1).factorial : ℝ) := by
  induction k with
  | zero => simp [eulerC]
  | succ k ih =>
    obtain ⟨hdeg, hlead⟩ := ih
    have hNZ : eulerC k ≠ 0 := by
      intro h
      have hf : 0 < ((k+1).factorial : ℝ) := by positivity
      rw [h, leadingCoeff_zero] at hlead
      exact hf.ne' hlead.symm
    have hmul : (((X : ℝ[X])^2-1)*eulerC k).natDegree = k+2 := by
      rw [natDegree_mul quadratic_ne_zero hNZ, quadratic_natDegree, hdeg,
        Nat.add_comm]
    constructor
    · rw [eulerC, eulerStep_derivative, natDegree_derivative, hmul]
      omega
    · rw [eulerC, eulerStep_derivative, leadingCoeff_derivative, leadingCoeff_mul,
        quadratic_leadingCoeff, one_mul, hlead, hmul,
        show (k+1+1).factorial = (k+1+1)*(k+1).factorial from Nat.factorial_succ (k+1)]
      push_cast
      ring

@[simp] theorem eulerC_natDegree (k : ℕ) : (eulerC k).natDegree = k :=
  (eulerC_degree_leading k).1

theorem eulerC_leadingCoeff (k : ℕ) : (eulerC k).leadingCoeff = ((k+1).factorial : ℝ) :=
  (eulerC_degree_leading k).2

theorem eulerC_leadingCoeff_pos (k : ℕ) : 0 < (eulerC k).leadingCoeff := by
  rw [eulerC_leadingCoeff]
  positivity

theorem eulerC_ne_zero (k : ℕ) : eulerC k ≠ 0 :=
  fun h => (eulerC_leadingCoeff_pos k).ne' (h ▸ leadingCoeff_zero)

private theorem quadratic_comp_neg :
    (((X : ℝ[X])^2)-1).comp (-X) = X^2-1 := by
  simp

theorem eulerC_comp_neg (k : ℕ) :
    (eulerC k).comp (-X) = C ((-1 : ℝ)^k)*eulerC k := by
  induction k with
  | zero => simp [eulerC]
  | succ k ih =>
    let P := (((X : ℝ[X])^2)-1)*eulerC k
    have hP : P.comp (-X) = C ((-1 : ℝ)^k)*P := by
      dsimp only [P]
      rw [mul_comp, quadratic_comp_neg, ih]
      ring
    have hd := congrArg derivative hP
    simp only [derivative_comp, derivative_neg, derivative_X, neg_one_mul, derivative_mul,
      derivative_C, zero_mul, zero_add] at hd
    change (eulerStep (eulerC k)).comp (-X) = C ((-1 : ℝ)^(k+1))*eulerStep (eulerC k)
    rw [eulerStep_derivative]
    change P.derivative.comp (-X) = C ((-1 : ℝ)^(k+1))*P.derivative
    rw [pow_succ, mul_neg_one, map_neg, neg_mul]
    simpa only [neg_neg] using congrArg Neg.neg hd

/-- Reflection changes the value by the sign of the degree. -/
theorem eulerC_eval_neg (k : ℕ) (r : ℝ) :
    (eulerC k).eval (-r) = (-1 : ℝ)^k*(eulerC k).eval r := by
  have h := congrArg (Polynomial.eval r) (eulerC_comp_neg k)
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using h

@[simp] theorem eulerC_eval_one (k : ℕ) : (eulerC k).eval 1 = (2 : ℝ)^k := by
  induction k with
  | zero => simp [eulerC]
  | succ k ih =>
    rw [eulerC, eulerStep]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C, ih,
      one_pow, sub_self, zero_mul, zero_add, mul_one, pow_succ]
    ring

@[simp] theorem eulerC_eval_neg_one (k : ℕ) : (eulerC k).eval (-1) = (-2 : ℝ)^k := by
  rw [eulerC_eval_neg, eulerC_eval_one, ← mul_pow]
  ring

theorem formulaC_eval_neg (j : ℕ) (r : ℝ) :
    (formulaC j).eval (-r) = (-1 : ℝ)^(j+4)*(formulaC j).eval r := by
  simp only [formulaC, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eulerC_eval_neg, pow_add]
  ring

@[simp] theorem formulaC_eval_one (j : ℕ) : (formulaC j).eval 1 = (2 : ℝ)^(j+4) := by
  simp [formulaC]

@[simp] theorem formulaC_eval_neg_one (j : ℕ) : (formulaC j).eval (-1) = (-2 : ℝ)^(j+4) := by
  rw [formulaC_eval_neg, formulaC_eval_one, ← mul_pow]
  ring

#print axioms eulerC_degree_leading
#print axioms eulerC_eval_neg
#print axioms eulerC_eval_neg_one
#print axioms formulaC_eval_neg

end KiwiLean.Wave56_7
