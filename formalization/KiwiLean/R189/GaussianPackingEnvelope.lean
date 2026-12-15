module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The geometric tail bound for the coarse initial Gaussian radius -/

namespace KiwiLean.R189.GaussianPackingEnvelope

private theorem shell_count_le_five_pow {j : ℕ} (pos : 0 < j) :
    (2*(j:ℝ)+3) ≤ 5^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      norm_num
    · have old := ih (Nat.pos_of_ne_zero hz)
      rw [pow_succ, Nat.cast_succ]
      nlinarith [show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg j]

theorem weighted_shell_le_geometric {j : ℕ} (pos : 0 < j) (n : ℕ) :
    (2*(j:ℝ)+3)^n * Real.exp (-Real.pi * (j:ℝ)^2 * ((n:ℝ)+1)^4) ≤ (1/2:ℝ)^j := by
  have j1 : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast pos
  have n0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have powN : 5 * (n:ℝ)+1 ≤ 3*((n:ℝ)+1)^4 := by
    nlinarith [pow_nonneg n0 2, pow_nonneg n0 3, pow_nonneg n0 4]
  have pLow : (5*(n:ℝ)+1)*j ≤ Real.pi * (j:ℝ)^2 * ((n:ℝ)+1)^4 := by
    have jle : (j:ℝ) ≤ (j:ℝ)^2 := by nlinarith
    calc
      _ ≤ (3*((n:ℝ)+1)^4)*j := mul_le_mul_of_nonneg_right powN (by positivity)
      _ ≤ (3*((n:ℝ)+1)^4)*(j:ℝ)^2 := mul_le_mul_of_nonneg_left jle (by positivity)
      _ ≤ _ := by
        have z := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
          (show 0 ≤ (j:ℝ)^2*((n:ℝ)+1)^4 by positivity)
        nlinarith only [z]
  have e5 : (5:ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have e1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ ((Real.exp 5)^j)^n * Real.exp (-Real.pi * (j:ℝ)^2 * ((n:ℝ)+1)^4) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        ((shell_count_le_five_pow pos).trans (pow_le_pow_left₀ (by norm_num) e5 _)) _) (Real.exp_nonneg _)
    _ = Real.exp (5*(j:ℝ)*(n:ℝ) - Real.pi * (j:ℝ)^2 * ((n:ℝ)+1)^4) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(j:ℝ)) := Real.exp_le_exp.mpr (by linarith [pLow])
    _ = (1 / Real.exp 1)^j := by
      rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) e1) _

end KiwiLean.R189.GaussianPackingEnvelope
