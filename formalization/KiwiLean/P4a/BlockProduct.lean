import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Ordered products with summably small perturbations, for the log-time
survival blocks. The rightmost new factor acts first on functions. -/

namespace KiwiLean.P4a.BlockProduct

open scoped BigOperators
open Finset

variable {R : Type*} [Ring R]

def product (A : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => product A n * A n

theorem expand (A : R) (E : ℕ → R) (n : ℕ) :
    product (fun j => A + E j) n =
      A^n + ∑ j ∈ range n, product (fun k => A + E k) j * E j * A^(n-1-j) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, mul_add, sum_range_succ]
    have h : ∀ j ∈ range n, n - 1 - j + 1 = n - j := by
      intro j hj
      have := mem_range.mp hj
      omega
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [← add_assoc]
    apply congrArg (· + product (fun j => A + E j) n * E n)
    calc
      product (fun j => A + E j) n * A =
          (A^n + ∑ j ∈ range n, product (fun k => A + E k) j * E j * A^(n-1-j)) * A :=
        congrArg (· * A) ih
      _ = A^(n+1) + ∑ j ∈ range n, product (fun k => A + E k) j * E j * A^(n-j) := by
        rw [add_mul, sum_mul, pow_succ]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [mul_assoc, ← pow_succ, h j hj]

section Norm

variable {S : Type*} [NormedRing S]

theorem norm_le_sum (A : S) (E : ℕ → S) {C : ℝ} (_hC : 0 ≤ C)
    (hA : ∀ n : ℕ, ‖A^n‖ ≤ C) (n : ℕ) :
    ‖product (fun j => A + E j) n‖ ≤
      C + ∑ j ∈ range n, ‖product (fun k => A + E k) j‖ * (C * ‖E j‖) := by
  rw [expand]
  refine (norm_add_le _ _).trans (add_le_add (hA n) ((norm_sum_le _ _).trans ?_))
  apply sum_le_sum
  intro j hj
  calc
    ‖product (fun k => A + E k) j * E j * A^(n-1-j)‖ ≤
        (‖product (fun k => A + E k) j‖ * ‖E j‖) * C := by
      exact (norm_mul_le _ _).trans
        (mul_le_mul (norm_mul_le _ _) (hA _) (norm_nonneg _) (by positivity))
    _ = _ := by ac_rfl

theorem scalar_product_expand (C : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    C * (∏ j ∈ range n, (1 + e j)) =
      C + ∑ j ∈ range n, (C * ∏ k ∈ range j, (1 + e k)) * e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ, ← mul_assoc, mul_add, mul_one]
    rw [← add_assoc, ← ih]

theorem uniform_product_bound (A : S) (E : ℕ → S) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ n : ℕ, ‖A^n‖ ≤ C) (n : ℕ) :
    ‖product (fun j => A + E j) n‖ ≤ C * ∏ j ∈ range n, (1 + C * ‖E j‖) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [scalar_product_expand]
    refine (norm_le_sum A E hC hA n).trans (add_le_add_right ?_ C)
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (ih j (mem_range.mp hj)) (by positivity)

theorem uniform_product_bound_exp (A : S) (E : ℕ → S) {C B : ℝ} (hC : 0 ≤ C)
    (hA : ∀ n : ℕ, ‖A^n‖ ≤ C) (hB : ∀ n, (∑ j ∈ range n, ‖E j‖) ≤ B) (n : ℕ) :
    ‖product (fun j => A + E j) n‖ ≤ C * Real.exp (C * B) := by
  refine (uniform_product_bound A E hC hA n).trans (mul_le_mul_of_nonneg_left ?_ hC)
  calc
    (∏ j ∈ range n, (1 + C * ‖E j‖)) ≤ ∏ j ∈ range n, Real.exp (C * ‖E j‖) := by
      refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
      rw [add_comm 1]; exact Real.add_one_le_exp (C * ‖E j‖)
    _ = Real.exp (∑ j ∈ range n, C * ‖E j‖) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (C * B) := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hB n) hC)

end Norm

end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.expand

#print axioms KiwiLean.P4a.BlockProduct.uniform_product_bound

#print axioms KiwiLean.P4a.BlockProduct.uniform_product_bound_exp
