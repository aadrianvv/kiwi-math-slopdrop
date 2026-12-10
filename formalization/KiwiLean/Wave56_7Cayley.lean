module

public import KiwiLean.Wave56_7Ordinary
public import KiwiLean.Wave56_7Euler
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differential recurrence for the Cayley-transformed Eulerian family.
The index is the degree, so index zero represents the Eulerian polynomial
of permutations on one letter. -/

@[expose] public section
namespace KiwiLean.Wave56_7
open Polynomial Filter Topology

noncomputable def eulerC : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => eulerStep (eulerC k)

/-- Cayley conjugates the ordinary differential recurrence to
`((X²−1) P)′` throughout the real domain of the substitution. -/
theorem eulerC_eval (k : ℕ) {r : ℝ} (hr : 1+r ≠ 0) :
    (eulerC k).eval r = (1+r)^k * (eulerOrd k).eval ((r-1)/(1+r)) := by
  induction k generalizing r with
  | zero => simp [eulerC,eulerOrd]
  | succ k ih =>
    let x := (r-1)/(1+r)
    let A := eulerOrd k
    have hsum : HasDerivAt (fun z : ℝ => 1+z) 1 r := (hasDerivAt_id' r).const_add 1
    have hsub : HasDerivAt (fun z : ℝ => z-1) 1 r := (hasDerivAt_id' r).sub_const 1
    have hx := hsub.fun_div hsum hr
    have hA := (A.hasDerivAt x).comp r hx
    have hfun := HasDerivAt.mul (hsum.pow k) hA
    have heq : (fun z : ℝ => (1+z)^k * A.eval ((z-1)/(1+z))) =ᶠ[𝓝 r]
        fun z => (eulerC k).eval z := by
      filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne hr] with z hz
      exact (ih hz).symm
    have hder := (hfun.congr_of_eventuallyEq heq.symm).unique ((eulerC k).hasDerivAt r)
    simp only [Pi.pow_apply, mul_one, one_mul, Function.comp_apply] at hder
    rw [eulerC, eulerOrd]
    simp only [eulerStep, ordinaryStep, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
      eval_C, ih hr, ← hder]
    dsimp only [x,A]
    cases k with
    | zero => simp; field_simp; ring
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      field_simp
      ring

/-- Six times Zhang–Kitaev's expression at size `j+5`, written using the
ordinary differential family. The literature formula is used for `j≥1`. -/
noncomputable def formulaOrd (j : ℕ) : ℝ[X] :=
  let n : ℝ := j + 5
  C 6 * eulerOrd (j+4) - C 26*X*eulerOrd (j+2) -
    C (15*n-30)*X*(X+1)*eulerOrd (j+1) -
    (C (3*n^2-12*n+10)*(X^3+X) + C (12*n^2-48*n+28)*X^2)*eulerOrd j

/-- The transformed polynomial, in the unscaled normalization of the proof. -/
noncomputable def formulaC (j : ℕ) : ℝ[X] :=
  let m : ℝ := j+3
  eulerC (j+4) - (X^2-1) * (C (13/3)*eulerC (j+2) +
    C (5*m)*X*eulerC (j+1) +
    (C (3*m^2-4)*X^2 - C (m^2) + C (8/3))*eulerC j)

/-- Exact conjugation of all six shifted terms in the descent formula. -/
theorem formulaC_eval (j : ℕ) {r : ℝ} (hr : 1+r ≠ 0) :
    6*(formulaC j).eval r = (1+r)^(j+4)*(formulaOrd j).eval ((r-1)/(1+r)) := by
  simp only [formulaC, formulaOrd, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X, eval_one, eulerC_eval _ hr, pow_add]
  field_simp
  ring

#print axioms formulaC_eval
#print axioms eulerC_eval
end KiwiLean.Wave56_7
