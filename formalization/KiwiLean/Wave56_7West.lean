module

public import Mathlib.Data.List.Permutation
import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# West's stack-sorting operation and descent polynomials

This file defines the permutation polynomials directly by counting words.
The cases with four and five letters are checked by kernel reduction.
-/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial

/-- Fuel-bounded evaluation of a stack pass. The full pass uses the word length. -/
def westSortFuel : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k+1, w => match w.max? with
    | none => []
    | some a =>
      westSortFuel k (w.take (w.idxOf a)) ++ westSortFuel k (w.drop (w.idxOf a + 1)) ++ [a]

private theorem westSortFuel_consistent (k : ℕ) :
    ∀ (k' : ℕ) (w : List ℕ), w.length ≤ k → w.length ≤ k' →
      westSortFuel k w = westSortFuel k' w := by
  induction k with
  | zero =>
    intro k' w hw _
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    cases k' <;> rfl
  | succ k ih =>
    intro k' w hw hw'
    cases k' with
    | zero =>
      have : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      rfl
    | succ k' =>
      cases ha : w.max? with
      | none => simp only [westSortFuel, ha]
      | some a =>
        have hi : w.idxOf a < w.length := List.idxOf_lt_length_of_mem (List.max?_mem ha)
        have hl : (w.take (w.idxOf a)).length < w.length := by
          simp only [List.length_take]; omega
        have hr : (w.drop (w.idxOf a + 1)).length < w.length := by
          simp only [List.length_drop]; omega
        simp only [westSortFuel, ha]
        rw [ih k' _ (by omega : (w.take (w.idxOf a)).length ≤ k) (by omega),
          ih k' _ (by omega : (w.drop (w.idxOf a + 1)).length ≤ k) (by omega)]

/-- The stack-sorting pass from Zhang–Kitaev, §1, recursively splits at the
largest letter, sorts both sides, and appends that letter. -/
def westStackSort (w : List ℕ) : List ℕ := westSortFuel w.length w

@[simp] theorem westStackSort_nil : westStackSort [] = [] := rfl

/-- The defining splitting equation in positional form. -/
theorem westStackSort_split (l r : List ℕ) (a : ℕ) (hna : a ∉ l)
    (hmax : ∀ b ∈ l ++ a :: r, b ≤ a) :
    westStackSort (l ++ a :: r) = westStackSort l ++ westStackSort r ++ [a] := by
  have ha : (l ++ a :: r).max? = some a :=
    List.max?_eq_some_iff.mpr ⟨by simp, hmax⟩
  have hi : (l ++ a :: r).idxOf a = l.length := by
    rw [List.idxOf_append, List.idxOf_of_notMem hna]
    simp
  have htake : (l ++ a :: r).take l.length = l := by simp
  have hdrop : (l ++ a :: r).drop (l.length + 1) = r := by simp
  have hlen : (l ++ a :: r).length = (l.length+r.length)+1 := by
    simp only [List.length_append, List.length_cons]; omega
  dsimp only [westStackSort]
  rw [hlen, westSortFuel, ha]
  dsimp only
  rw [hi, htake, hdrop,
    westSortFuel_consistent (l.length+r.length) l.length l (by omega) le_rfl,
    westSortFuel_consistent (l.length+r.length) r.length r (by omega) le_rfl]

/-- Adjacent strict descents of the original permutation word. -/
def westDescents (w : List ℕ) : ℕ :=
  (w.zipWith (fun a b => decide (b < a)) w.tail).countP id

/-- All permutations of the paper's alphabet `{1,...,n}`. -/
def westPermutations (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).permutations'

theorem mem_westPermutations {n : ℕ} {w : List ℕ} :
    w ∈ westPermutations n ↔ w.Perm (List.range' 1 n) :=
  List.mem_permutations'

theorem nodup_westPermutations (n : ℕ) : (westPermutations n).Nodup :=
  (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_range'))

/-- Exactly the permutation words that reach the identity after the given number of passes. -/
def westSortableWords (n t : ℕ) : List (List ℕ) :=
  (westPermutations n).filter fun w => decide ((westStackSort^[t]) w = List.range' 1 n)

theorem mem_westSortableWords {n t : ℕ} {w : List ℕ} :
    w ∈ westSortableWords n t ↔
      w.Perm (List.range' 1 n) ∧ (westStackSort^[t]) w = List.range' 1 n := by
  simp [westSortableWords, mem_westPermutations]

theorem nodup_westSortableWords (n t : ℕ) : (westSortableWords n t).Nodup :=
  (nodup_westPermutations n).filter _

/-- Number of sortable words of each possible descent count, starting with zero. -/
def westDescentCoeffs (n t : ℕ) : List ℕ :=
  (List.range (max 1 n)).map fun d =>
    (westSortableWords n t).countP fun w => decide (westDescents w = d)

/-- Actual coefficients of the Eulerian polynomial, indexed by the number of descents. -/
def eulerianDescentCoeffs (n : ℕ) : List ℕ :=
  (List.range (max 1 n)).map fun d =>
    (westPermutations n).countP fun w => decide (westDescents w = d)

/-- The descent polynomial of permutations sortable in `t` passes. -/
noncomputable def westDescentPoly (n t : ℕ) : Polynomial ℝ :=
  ((westSortableWords n t).map fun w => X ^ westDescents w).sum

/-- The Eulerian polynomial defined by summing over all permutations. -/
noncomputable def eulerianDescentPoly (n : ℕ) : Polynomial ℝ :=
  ((westPermutations n).map fun w => X ^ westDescents w).sum

theorem westDescentCoeffs_four : westDescentCoeffs 4 0 = [1, 0, 0, 0] := by decide

theorem westDescentCoeffs_five : westDescentCoeffs 5 1 = [1, 10, 20, 10, 1] := by decide

private theorem coeff_descent_sum (l : List (List ℕ)) (d : ℕ) :
    (((l.map fun w => (X : Polynomial ℝ) ^ westDescents w).sum).coeff d) =
      (l.countP (fun w => decide (westDescents w = d)) : ℝ) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    by_cases h : westDescents w = d
    · simp [coeff_X_pow, h, ih, add_comm]
    · simp [coeff_X_pow, h, Ne.symm h, ih]

theorem westDescentPoly_coeff (n t d : ℕ) :
    (westDescentPoly n t).coeff d =
      ((westSortableWords n t).countP (fun w => decide (westDescents w = d)) : ℝ) :=
  coeff_descent_sum _ _

theorem eulerianDescentPoly_coeff (n d : ℕ) :
    (eulerianDescentPoly n).coeff d =
      ((westPermutations n).countP (fun w => decide (westDescents w = d)) : ℝ) :=
  coeff_descent_sum _ _

theorem westDescentPoly_coeff_of_ge {n t d : ℕ} (hn : 0 < n) (hd : n ≤ d) :
    (westDescentPoly n t).coeff d = 0 := by
  rw [westDescentPoly_coeff]
  suffices (westSortableWords n t).countP (fun w => decide (westDescents w = d)) = 0 by
    exact_mod_cast this
  apply List.countP_eq_zero.mpr
  intro w hw
  have hlen : w.length = n := ((mem_westSortableWords.mp hw).1.length_eq).trans (by simp)
  have hle : westDescents w ≤ w.length - 1 := by
    unfold westDescents
    apply List.countP_le_length.trans
    rw [List.length_zipWith, List.length_tail]
    exact min_le_right _ _
  simp only [decide_eq_true_eq]
  omega

private theorem westDescentPoly_coeff_getD (n t d : ℕ) (hd : d < max 1 n) :
    (westDescentPoly n t).coeff d =
      ((westDescentCoeffs n t).getD d 0 : ℝ) := by
  rw [westDescentPoly_coeff, List.getD_eq_getElem _ _ (by simpa [westDescentCoeffs] using hd)]
  simp only [westDescentCoeffs, List.getElem_map, List.getElem_range]

theorem westDescentPoly_four : westDescentPoly 4 0 = 1 := by
  have hwords : westSortableWords 4 0 = [[1, 2, 3, 4]] := by decide
  unfold westDescentPoly
  rw [hwords]
  simp [show westDescents [1, 2, 3, 4] = 0 by decide]

theorem westDescentPoly_five :
    westDescentPoly 5 1 = X^4 + C 10 * X^3 + C 20 * X^2 + C 10 * X + 1 := by
  ext d
  by_cases hd : d < 5
  · have hd' : d < max 1 5 := by omega
    have h := westDescentPoly_coeff_getD 5 1 d hd'
    rw [westDescentCoeffs_five] at h
    rw [h]
    interval_cases d <;> norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  · rw [westDescentPoly_coeff_of_ge (by omega) (by omega)]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    have h2 : d ≠ 2 := by omega
    have h3 : d ≠ 3 := by omega
    have h4 : d ≠ 4 := by omega
    simp [h0, Ne.symm h1, h2, h3, h4]

/-- Exact content of the positive-size formula from Zhang–Kitaev, Theorem 2.
This proposition isolates the published combinatorial identity from the
real-rootedness argument, using the actual descent polynomials on both sides. -/
def ZhangKitaevFormula : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    C (6 : ℝ) * westDescentPoly n (n - 4) =
      C (6 : ℝ) * eulerianDescentPoly n
        - C (26 : ℝ) * X * eulerianDescentPoly (n - 2)
        - C (15 * (n : ℝ) - 30) * X * (X+1) * eulerianDescentPoly (n - 3)
        - (C (3 * (n : ℝ)^2 - 12 * n + 10) * (X^3+X)
          + C (12 * (n : ℝ)^2 - 48 * n + 28) * X^2) * eulerianDescentPoly (n - 4)

#print axioms westStackSort_split
#print axioms westDescentCoeffs_four
#print axioms westDescentCoeffs_five
#print axioms westDescentPoly_four
#print axioms westDescentPoly_five

end KiwiLean.Wave56_7
