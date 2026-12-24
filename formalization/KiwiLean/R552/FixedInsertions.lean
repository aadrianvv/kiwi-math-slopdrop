import KiwiLean.R552.BalancedInsertions

/-!
# Uniform completion bound for arbitrary fixed insertions

This is the arithmetic form of SPARSE (2). The number of deletions on
one side of all the blocks need not equal the number on the other side.
Only their combined size enters the bound.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
namespace KiwiLean.R552.Sparse

variable {q d h : ℕ}

private lemma rect_prod (d : ℕ) (a b j : Fin q → ℕ) :
    (∏ i, rect d (a i) (b i) (j i) : ℕ) =
      (∏ i, (d-a i).choose (j i)) * (∏ i, (d-b i).choose (j i)) *
      ∏ i, (j i)! := by
  simp [rect,prod_mul_distrib]

private lemma double_le (x y : ℕ) : 2 * (x*y) ≤ x*x + y*y := by
  have h : 2 * ((x : ℤ)*y) ≤ (x : ℤ)*x + (y : ℤ)*y := by
    nlinarith [sq_nonneg ((x : ℤ)-y)]
  exact_mod_cast h

lemma pair_average (d : ℕ) (a b j : Fin q → ℕ) :
    2 * (∏ i, rect d (a i) (b i) (j i)) ≤
      (∏ i, rect d (a i) (a i) (j i)) + ∏ i, rect d (b i) (b i) (j i) := by
  rw [rect_prod,rect_prod,rect_prod,← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (double_le _ _)

lemma averaging {a b u v : Fin q → ℕ} (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d)
    (huv : ∀ i, a i+b i = u i+v i ∧ min (a i) (b i) ≤ u i ∧ min (a i) (b i) ≤ v i)
    (k : ℕ) :
    2 * completions d a b k ≤ completions d u u k + completions d v v k := by
  unfold completions
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  refine le_trans (Nat.mul_le_mul_left 2 ?_) (pair_average d u v j)
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  exact fun i _ => Nat.mul_le_mul_right _ (deletion_balance (ha i) (hb i)
    (huv i).1 (huv i).2.1 (huv i).2.2 (j i))

/-- Uniform completion bound for arbitrary deletion vectors `a` and `b`
with `2h` endpoints removed. The index `k` counts added *completion*
edges, so the final matching has size `k+h`. -/
theorem fixed_insertions (hd : 0 < d) {a b : Fin q → ℕ}
    (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d)
    (ht : ∑ i, (a i + b i) = 2*h) (k : ℕ) :
    (completions d a b k : ℝ) ≤
      (Real.exp 1 / d)^h * (matchingCount (blockGraph q d) (k+h) : ℝ) := by
  obtain ⟨u,v,hu,hv,huv⟩ := equal_budgets ht
  have hud (i) : u i ≤ d := by have := huv i; have := ha i; have := hb i; omega
  have hvd (i) : v i ≤ d := by have := huv i; have := ha i; have := hb i; omega
  have hA : 2 * (completions d a b k : ℝ) ≤
      (completions d u u k : ℝ) + (completions d v v k : ℝ) := by
    exact_mod_cast averaging ha hb huv k
  linarith [balanced_insertions hd hud hu k,balanced_insertions hd hvd hv k]

theorem fixed_insertions_coeff (hd : 0 < d) {a b : Fin q → ℕ}
    (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d)
    (ht : ∑ i, (a i + b i) = 2*h) (k : ℕ) :
    ((∏ i, factors d a b i).coeff k : ℝ) ≤
      (Real.exp 1 / d)^h * ((blockPolynomial d ^ q).coeff (k+h) : ℝ) := by
  rw [← completions_eq_coeff,← matchingCount_blockGraph]
  exact fixed_insertions hd ha hb ht k

#print axioms fixed_insertions
#print axioms fixed_insertions_coeff
end KiwiLean.R552.Sparse
