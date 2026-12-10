import KiwiLean.Wave45_3Support.CountDP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Tactic.Ring

namespace KiwiLean.Wave45_3

open Finset
open scoped BigOperators
variable {n : ℕ}

private theorem sum_ofFn {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem prefix_get {M : ℕ} (f : Fin (M+1) → ℕ) (t : Fin (M+1)) :
    ((List.ofFn f).scanl (· + ·) 0).tail[t.val]'(by simpa using Nat.lt_succ_iff.mp t.isLt) =
      ∑ s ∈ Iic t, f s := by
  rw [List.getElem_tail, List.getElem_scanl, ← List.sum_eq_foldl_nat]
  have h : t.val + 1 ≤ M+1 := t.isLt
  have ht : Fin.castLE h (Fin.last t.val) = t := rfl
  rw [← Fin.ofFn_take_eq_take_ofFn h, sum_ofFn]
  calc
    _ = ∑ s ∈ Iic (Fin.castLE h (Fin.last t.val)), f s := by
      rw [Fin.sum_Iic_castLE]
      have he : Iic (Fin.last t.val) = univ :=
        eq_univ_of_forall (fun i => mem_Iic.mpr (Fin.le_last i))
      rw [he]
      rfl
    _ = _ := congrArg (fun u => ∑ s ∈ Iic u, f s) ht

/-- Row mask evaluated in a single pass alongside the prefix sums. -/
def maskedRow (M : ℕ) (lo hi : ℕ) (row : List ℕ) : List ℕ :=
  (List.ofFn (fun t : Fin (M+1) => decide (lo ≤ t.val ∧ t.val ≤ hi))).zipWith
    (fun ok value => if ok then value else 0) ((row.scanl (· + ·) 0).tail)

private theorem maskedRow_eq (M lo hi : ℕ) (f : Fin (M+1) → ℕ) :
    maskedRow M lo hi (List.ofFn f) =
      List.ofFn (fun t : Fin (M+1) =>
        if lo ≤ t.val ∧ t.val ≤ hi then ∑ s ∈ Iic t, f s else 0) := by
  apply List.ext_getElem
  · simp [maskedRow]
  · intro j h₁ h₂
    have hj : j < M+1 := by simpa using h₂
    simp only [maskedRow, List.getElem_zipWith, List.getElem_ofFn]
    by_cases h : lo ≤ j ∧ j ≤ hi
    · simpa [h] using prefix_get f ⟨j,hj⟩
    · simp [h]

/-- Only the previous row is passed to the transition. No lookup by list index occurs. -/
def rollingRows (M : ℕ) (L U : ℕ → ℕ) : ℕ → List ℕ
  | 0 =>
    let lo := L 0
    let hi := U 0
    List.ofFn (fun t : Fin (M+1) => if lo ≤ t.val ∧ t.val ≤ hi then 1 else 0)
  | a+1 => maskedRow M (L (a+1)) (U (a+1)) (rollingRows M L U a)

theorem rollingRows_eq (M : ℕ) (L U : ℕ → ℕ) (a : ℕ) :
    rollingRows M L U a = List.ofFn (dp M L U a) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [rollingRows, ih, maskedRow_eq]; rfl

/-- Executable count of one band (or adjacent-band intersection). -/
def rollingCount (c d : Fin n) : ℕ :=
  (rollingRows (K n) (lowerAt c) (upperAt d) n).foldl (· + ·) 0

theorem rollingCount_eq (c d : Fin n) : rollingCount c d = tabulatedCount c d := by
  rw [rollingCount, rollingRows_eq, ← List.sum_eq_foldl_nat, sum_ofFn]
  rfl

/-- Executable answer, using one diagonal count per column and an overlap count
for each column other than the first. -/
def countRolling (n : ℕ) : ℕ :=
  (List.ofFn (fun c : Fin n =>
    rollingCount c c - if c.val = 0 then 0 else rollingCount c (prev c))).foldl (· + ·) 0

theorem countRolling_correct {n : ℕ} (hn : 0 < n) :
    countRolling n =
      Fintype.card {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e} := by
  rw [countRolling, ← List.sum_eq_foldl_nat, sum_ofFn, count_unique_positions hn]
  simp only [rollingCount_eq]

/-- Number of additions made by the prefix scans of a band. Each previous row
element calls the addition function once. The seed row does not scan. -/
def prefixAdditions (M : ℕ) (L U : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => prefixAdditions M L U a + (rollingRows M L U a).length

theorem prefixAdditions_eq (M : ℕ) (L U : ℕ → ℕ) (a : ℕ) :
    prefixAdditions M L U a = a * (M+1) := by
  induction a with
  | zero => simp [prefixAdditions]
  | succ a ih =>
    rw [prefixAdditions, ih, rollingRows_eq, List.length_ofFn, Nat.succ_mul]

/-- Upper bound on scalar arithmetic (not bit complexity or loop control)
for one band: two operations for K, at most eight for both bounds per row,
one addition per prefix scan input, and one per final fold input. -/
def bandArithmetic (c d : Fin n) : ℕ :=
  2 + 8*(n+1) + prefixAdditions (K n) (lowerAt c) (upperAt d) n +
    (rollingRows (K n) (lowerAt c) (upperAt d) n).length

theorem bandArithmetic_eq (c d : Fin n) :
    bandArithmetic c d = 2 + (n+1)*(8+(K n+1)) := by
  rw [bandArithmetic, prefixAdditions_eq, rollingRows_eq, List.length_ofFn]
  ring

/-- Cost model for the same column traversal as `countRolling`.
The extra three operations cover the outer addition, subtraction, and
the evaluation of `prev` when needed. -/
def countArithmetic (n : ℕ) : ℕ :=
  ∑ c : Fin n, (bandArithmetic c c +
    (if c.val = 0 then 0 else bandArithmetic c (prev c)) + 3)

theorem countArithmetic_quartic {n : ℕ} (hn : 0 < n) :
    countArithmetic n ≤ 47 * n^4 := by
  have hn1 : 1 ≤ n := hn
  have hnsq : 1 ≤ n*n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hband (c d : Fin n) : bandArithmetic c d ≤ 22 * n^3 := by
    rw [bandArithmetic_eq]
    have hK : K n + 1 ≤ n*n := by
      unfold K
      have hh : n ≤ n*n := by simpa using Nat.mul_le_mul_left n hn1
      omega
    calc
      _ ≤ 2 + (2*n) * (9*(n*n)) := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul <;> omega
      _ = 2 + 18*n^3 := by ring
      _ ≤ 22*n^3 := by
        have hcube : 1 ≤ n^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
        omega
  unfold countArithmetic
  calc
    _ ≤ ∑ _ : Fin n, (47 * n^3) := by
      apply Finset.sum_le_sum
      intro c _
      have h := hband c c
      have h' := hband c (prev c)
      have hcube : 1 ≤ n^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
      split <;> omega
    _ = _ := by simp; ring

#print axioms countRolling_correct
#print axioms countArithmetic_quartic

end KiwiLean.Wave45_3
