import KiwiLean.R229.Nested
import Mathlib.Tactic

/-!
# R229: log-concavity of the truncated drops

For a nonnegative sequence `f` on the integers, `F f i j` is the sum of `f` over the integer interval
`[i, j]`, zero for `i > j`, and `G f i n` is the sum of `f` over the `n` consecutive integers starting
at `i`.  This file collects the interval bookkeeping and turns the log-concavity inequality
`f (x-1) f y ≤ f x f (y-1)` into the two interval-sum comparisons of the manuscript's Lemma 3.
-/

namespace KiwiLean.R229
open Finset

/-- The sum of `f` over `n` consecutive integers starting at `i`. -/
noncomputable def G (f : ℤ → ℤ) (i : ℤ) (n : ℕ) : ℤ := ∑ m ∈ Finset.range n, f (i + (m : ℤ))

/-- The sum of `f` over the integer interval `[i, j]`. -/
noncomputable def F (f : ℤ → ℤ) (i j : ℤ) : ℤ := ∑ s ∈ Finset.Icc i j, f s

variable {f : ℤ → ℤ}

theorem F_eq_G (i j : ℤ) : F f i j = G f i (j - i + 1).toNat := by
  rw [F, G]
  by_cases h : i ≤ j
  · exact sum_Icc_range f h
  · have hz : (j - i + 1).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [Finset.Icc_eq_empty_of_lt (by omega), hz]
    simp

theorem G_nonneg (hf : ∀ s, 0 ≤ f s) (i n) : 0 ≤ G f i n :=
  Finset.sum_nonneg (fun _ _ => hf _)

theorem G_succ (i : ℤ) (n : ℕ) : G f i (n + 1) = G f i n + f (i + (n : ℤ)) :=
  Finset.sum_range_succ _ _

theorem G_add (i : ℤ) (n m : ℕ) : G f i (n + m) = G f i n + G f (i + (n : ℤ)) m := by
  rw [G, G, G, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl (fun t _ => by congr 1; push_cast; ring)

theorem G_mono (hf : ∀ s, 0 ≤ f s) (i : ℤ) {n m : ℕ} (h : n ≤ m) : G f i n ≤ G f i m :=
  sum_range_mono (fun t => f (i + (t : ℤ))) (fun _ => hf _) h

theorem F_nonneg (hf : ∀ s, 0 ≤ f s) (i j : ℤ) : 0 ≤ F f i j :=
  Finset.sum_nonneg (fun _ _ => hf _)

theorem F_empty {i j : ℤ} (h : j < i) : F f i j = 0 := by
  rw [F, Finset.Icc_eq_empty_of_lt h]
  simp

/-- Adding the top element of a segment. -/
theorem F_succ_top {i j : ℤ} (h : i ≤ j + 1) : F f i (j + 1) = F f i j + f (j + 1) := by
  have h2 : (0 : ℤ) ≤ j - i + 1 := by omega
  have hstep : j + 1 - i + 1 = (j - i + 1) + 1 := by ring
  rw [F_eq_G, F_eq_G, hstep, toNat_add_one h2, G_succ]
  congr 2
  rw [Int.toNat_of_nonneg h2]
  ring

/-- Adding the bottom element of a segment. -/
theorem F_pred_bot {i j : ℤ} (h : i - 1 ≤ j) : F f (i - 1) j = f (i - 1) + F f i j := by
  have h2 : (0 : ℤ) ≤ j - i + 1 := by omega
  have hstep : j - (i - 1) + 1 = (j - i + 1) + 1 := by ring
  rw [F_eq_G, F_eq_G, hstep, toNat_add_one h2, Nat.add_comm]
  rw [G_add]
  simp [G]

/-- Removing the top element again, in reverse. -/
theorem F_eq_succ_top {i j : ℤ} (h : i ≤ j + 1) : F f i j + f (j + 1) = F f i (j + 1) :=
  (F_succ_top h).symm

/-- Segment sums of a nonnegative sequence are monotone in the segment. -/
theorem F_le (hf : ∀ s, 0 ≤ f s) {a a' b b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    F f a b ≤ F f a' b' := by
  rcases lt_or_ge b a with h | hab
  · rw [F_empty h]
    exact F_nonneg hf _ _
  · have h := sum_range_le (f := f) hf (c := a) (L := a') (k := b) (k' := b') ha hb
    rw [F_eq_G, F_eq_G]
    exact h

/-- **Summed log-concavity at the left endpoint**: `f(i-1)` times a segment above `i` is bounded by
`f i` times the segment one step lower. -/
theorem F_mul_left (_hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i : ℤ) :
    ∀ n : ℕ, f (i - 1) * F f (i + 1) ((i : ℤ) + 1 + n) ≤ f i * F f i ((i : ℤ) + n) := by
  intro n
  induction n with
  | zero =>
    have hz1 : (i : ℤ) + 1 + ((0 : ℕ) : ℤ) = i + 1 := by push_cast; ring
    have hz2 : (i : ℤ) + ((0 : ℕ) : ℤ) = i := by push_cast; ring
    rw [F, F, hz1, hz2, Finset.Icc_self, Finset.Icc_self]
    simp only [Finset.sum_singleton]
    have h := hlc i (i + 1) (by omega)
    rwa [show i + 1 - 1 = i from by ring] at h
  | succ m ih =>
    have h1 : F f ((i : ℤ) + 1) ((i : ℤ) + 1 + (m : ℤ) + 1)
        = F f ((i : ℤ) + 1) ((i : ℤ) + 1 + (m : ℤ)) + f ((i : ℤ) + 1 + (m : ℤ) + 1) := by
      refine F_succ_top (f := f) (by omega)
    have h2 : F f i ((i : ℤ) + (m : ℤ) + 1)
        = F f i ((i : ℤ) + (m : ℤ)) + f ((i : ℤ) + (m : ℤ) + 1) := by
      refine F_succ_top (f := f) (by omega)
    have hstep : f (i - 1) * f ((i : ℤ) + 1 + (m : ℤ) + 1)
        ≤ f i * f ((i : ℤ) + (m : ℤ) + 1) := by
      have h := hlc i ((i : ℤ) + 1 + (m : ℤ) + 1) (by omega)
      convert h using 3
      ring
    have hcast1 : ((i : ℤ) + 1 + ((m + 1 : ℕ) : ℤ)) = (i : ℤ) + 1 + (m : ℤ) + 1 := by
      push_cast; ring
    have hcast2 : ((i : ℤ) + ((m + 1 : ℕ) : ℤ)) = (i : ℤ) + (m : ℤ) + 1 := by
      push_cast; ring
    rw [hcast1, hcast2, h1, h2]
    nlinarith [hstep, ih]

/-- The summed left-endpoint inequality in the interval form of the manuscript. -/
theorem F_mul_left_Icc (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i j : ℤ) :
    f (i - 1) * F f (i + 1) (j + 1) ≤ f i * F f i j := by
  rcases lt_or_ge j i with h | h
  · rw [F_empty (by omega), mul_zero]
    exact mul_nonneg (hf i) (F_nonneg hf i j)
  · have hn : (((j - i).toNat : ℕ) : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
    have h1 : (i : ℤ) + 1 + (((j - i).toNat : ℕ) : ℤ) = j + 1 := by rw [hn]; ring
    have h2 : (i : ℤ) + (((j - i).toNat : ℕ) : ℤ) = j := by rw [hn]; ring
    have := F_mul_left hf hlc i (j - i).toNat
    rwa [h1, h2] at this

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.F_eq_G
#print axioms KiwiLean.R229.F_le
#print axioms KiwiLean.R229.F_mul_left
#print axioms KiwiLean.R229.F_mul_left_Icc

end KiwiLean.R229
