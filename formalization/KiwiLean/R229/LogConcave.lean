import KiwiLean.R229.Nested
import Mathlib.Tactic

/-!
# R229: log-concavity of the truncated drops

For a nonnegative sequence `f` on the integers, `F f i j` is the sum of `f` over the integer interval
`[i, j]`, zero for `i > j`, and `G f i n` is the sum of `f` over the `n` consecutive integers starting
at `i`.  This file collects the interval bookkeeping and turns the log-concavity inequality
`f (x-1) f y ≤ f x f (y-1)` into the two interval-sum comparisons of the manuscript's Lemma 3.
-/

set_option maxHeartbeats 1000000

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

/-- Bottom decomposition, with both endpoints explicit. -/
theorem F_bot (i j : ℤ) (h : i - 1 ≤ j) : F f (i - 1) j = f (i - 1) + F f i j :=
  F_pred_bot (f := f) (i := i) (j := j) h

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

/-- Splitting a segment at its bottom element. -/
theorem G_cons (i : ℤ) (n : ℕ) : G f i (n + 1) = G f (i + 1) n + f i := by
  rw [G, G, Finset.sum_range_succ']
  congr 1
  · exact Finset.sum_congr rfl (fun t _ => by congr 1; push_cast; ring)
  · push_cast
    simp

/-- Bottom decomposition without arithmetic in the endpoints: for `i ≤ j`, the segment `[i, j]` is
`f i` plus the segment `[i+1, j]`. -/
theorem F_bot_gen {i j : ℤ} (h : i ≤ j) : F f i j = f i + F f (i + 1) j := by
  rw [F_eq_G (f := f) i j, F_eq_G (f := f) (i + 1) j]
  have hx : (0 : ℤ) ≤ j - i := by omega
  have hn1 : (j - i + 1).toNat = (j - i).toNat + 1 := toNat_add_one hx
  have e : ((j : ℤ) - (i + 1) + 1).toNat = (j - i).toNat := by
    congr 1
    ring
  rw [hn1, e, G_cons]
  ring

/-- Top decomposition without arithmetic in the endpoints: for `i ≤ j`, the segment `[i, j]` is the
segment `[i, j-1]` plus `f j`. -/
theorem F_top_gen {i j : ℤ} (h : i ≤ j) : F f i j = F f i (j - 1) + f j := by
  rw [F_eq_G (f := f) i j, F_eq_G (f := f) i (j - 1)]
  have hx : (0 : ℤ) ≤ j - i := by omega
  have hn1 : (j - i + 1).toNat = (j - i).toNat + 1 := toNat_add_one hx
  have e : ((j : ℤ) - 1 - i + 1).toNat = (j - i).toNat := by
    congr 1
    ring
  rw [hn1, e]
  conv_lhs => rw [G_succ]
  congr 1
  rw [Int.toNat_of_nonneg hx]
  ring_nf

/-- **Summed log-concavity at the right endpoint**, in shifted form: for a fixed top `b` and any
nonnegative shift `k`, `f(b+1+k)` times a segment of `n+1` terms ending at `b` is bounded by `f(b+k)`
times the same segment shifted up by one. -/
theorem G_mul_right (_hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (b : ℤ) (k : ℕ) :
    ∀ n : ℕ, f (b + 1 + (k : ℤ)) * G f ((b : ℤ) - (n : ℤ)) (n + 1)
      ≤ f (b + (k : ℤ)) * G f ((b : ℤ) - (n : ℤ) + 1) (n + 1) := by
  intro n
  induction n with
  | zero =>
    have hz : (b : ℤ) - ((0 : ℕ) : ℤ) = b := by push_cast; ring
    have hG1 : G f b 1 = f b := by simp [G]
    have hG2 : G f (b + 1) 1 = f (b + 1) := by simp [G]
    rw [hz, hG1, hG2]
    have h := hlc (b + 1) (b + 1 + (k : ℤ)) (by omega)
    rw [show b + 1 + (k : ℤ) - 1 = b + (k : ℤ) from by ring,
      show b + 1 - 1 = b from by ring] at h
    calc f (b + 1 + (k : ℤ)) * f b = f b * f (b + 1 + (k : ℤ)) := by ring
      _ ≤ f (b + 1) * f (b + (k : ℤ)) := h
      _ = f (b + (k : ℤ)) * f (b + 1) := by ring
  | succ m ih =>
    have hb1 : (b : ℤ) - (((m + 1 : ℕ)) : ℤ) = b - (m : ℤ) - 1 := by push_cast; ring
    have hL : G f ((b : ℤ) - (m : ℤ) - 1) (m + 2)
        = G f ((b : ℤ) - (m : ℤ)) (m + 1) + f ((b : ℤ) - (m : ℤ) - 1) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, G_cons,
        show (b : ℤ) - (m : ℤ) - 1 + 1 = b - (m : ℤ) from by ring]
    have hR : G f ((b : ℤ) - (m : ℤ) - 1 + 1) (m + 2)
        = G f ((b : ℤ) - (m : ℤ) + 1) (m + 1) + f ((b : ℤ) - (m : ℤ)) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, G_cons,
        show (b : ℤ) - (m : ℤ) - 1 + 1 = b - (m : ℤ) from by ring]
    have hstep : f (b + 1 + (k : ℤ)) * f ((b : ℤ) - (m : ℤ) - 1)
        ≤ f (b + (k : ℤ)) * f ((b : ℤ) - (m : ℤ)) := by
      have h := hlc ((b : ℤ) - (m : ℤ)) (b + 1 + (k : ℤ)) (by omega)
      rw [show b + 1 + (k : ℤ) - 1 = b + (k : ℤ) from by ring] at h
      calc f (b + 1 + (k : ℤ)) * f ((b : ℤ) - (m : ℤ) - 1)
          = f ((b : ℤ) - (m : ℤ) - 1) * f (b + 1 + (k : ℤ)) := by ring
        _ ≤ f ((b : ℤ) - (m : ℤ)) * f (b + (k : ℤ)) := h
        _ = f (b + (k : ℤ)) * f ((b : ℤ) - (m : ℤ)) := by ring
    rw [hb1, hL, hR]
    nlinarith [hstep, ih]

/-- The right-endpoint inequality in interval form. -/
theorem F_mul_right_Icc (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i j : ℤ) :
    f (j + 1) * F f i j ≤ f j * F f (i + 1) (j + 1) := by
  rcases lt_or_ge j i with h | h
  · rw [F_empty h, mul_zero]
    exact mul_nonneg (hf j) (F_nonneg hf _ _)
  · have hn : (((j - i).toNat : ℕ) : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
    have hn1 : (j - i + 1).toNat = (j - i).toNat + 1 := toNat_add_one (by omega)
    have h1 : F f i j = G f ((j : ℤ) - (((j - i).toNat : ℕ) : ℤ)) (((j - i).toNat : ℕ) + 1) := by
      rw [F_eq_G, hn1]
      congr 1
      rw [hn]
      ring
    have h2 : F f (i + 1) (j + 1)
        = G f ((j : ℤ) - (((j - i).toNat : ℕ) : ℤ) + 1) (((j - i).toNat : ℕ) + 1) := by
      rw [F_eq_G]
      have hn2 : (j + 1 - (i + 1) + 1).toNat = (j - i).toNat + 1 := by
        rw [show j + 1 - (i + 1) + 1 = j - i + 1 from by ring, hn1]
      rw [hn2]
      congr 1
      rw [hn]
      ring
    rw [h1, h2]
    simpa using G_mul_right hf hlc j 0 (j - i).toNat

/-- The shifted right-endpoint bound: `f(j+1)` times the segment `[i+1, j-1]` is at most `f j` times
the segment `[i+2, j]`. -/
theorem F_mul_right_shift (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) {i j : ℤ} (h : i + 2 ≤ j) :
    f (j + 1) * F f (i + 1) (j - 1) ≤ f j * F f (i + 2) j := by
  have hx : (0 : ℤ) ≤ j - i - 2 := by omega
  have hn : (((j - i - 2).toNat : ℕ) : ℤ) = j - i - 2 := Int.toNat_of_nonneg hx
  have hn1 : ((j - i - 2).toNat : ℕ) + 1 = (j - i - 1).toNat := by
    rw [← toNat_add_one hx]
    congr 1
    ring
  have h1 : F f (i + 1) (j - 1) = G f (i + 1) (((j - i - 2).toNat : ℕ) + 1) := by
    rw [F_eq_G]
    have e : (j : ℤ) - 1 - (i + 1) + 1 = j - i - 1 := by ring
    rw [e, ← hn1]
  have h2 : F f (i + 2) j = G f (i + 2) (((j - i - 2).toNat : ℕ) + 1) := by
    rw [F_eq_G]
    have e : (j : ℤ) - (i + 2) + 1 = j - i - 1 := by ring
    rw [e, ← hn1]
  rw [h1, h2]
  have hstep := G_mul_right hf hlc (j - 1) 1 (j - i - 2).toNat
  have e1 : (j : ℤ) - 1 + 1 + ((1 : ℕ) : ℤ) = j + 1 := by push_cast; ring
  have e2 : (j : ℤ) - 1 + ((1 : ℕ) : ℤ) = j := by push_cast; ring
  have e3 : (j : ℤ) - 1 - (((j - i - 2).toNat : ℕ) : ℤ) = i + 1 := by rw [hn]; ring
  have e4 : (j : ℤ) - 1 - (((j - i - 2).toNat : ℕ) : ℤ) + 1 = i + 2 := by rw [hn]; ring
  rw [e1, e2, e3] at hstep
  have e5 : (i : ℤ) + 1 + 1 = i + 2 := by ring
  rw [e5] at hstep
  exact hstep

/-- The left-endpoint bound against the full segment: `f(i-1)` times `[i+1, j-1]` is at most `f i`
times `[i, j]`. -/
theorem F_mul_left_shift (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i j : ℤ) :
    f (i - 1) * F f (i + 1) (j - 1) ≤ f i * F f i j := by
  have h := F_mul_left_Icc hf hlc i (j - 2)
  rw [show j - 2 + 1 = j - 1 from by ring] at h
  have hle : F f i (j - 2) ≤ F f i j := F_le hf (le_refl _) (by omega)
  have h2 : f i * F f i (j - 2) ≤ f i * F f i j :=
    mul_le_mul_of_nonneg_left hle (hf i)
  linarith

/-- Splitting a segment into its two endpoints and the inner segment. -/
theorem F_split3 {i j : ℤ} (h : i + 1 ≤ j) :
    F f i j = F f (i + 1) (j - 1) + f i + f j := by
  have h1 : F f i j = F f i (j - 1) + f j := F_top_gen (f := f) (i := i) (j := j) (by omega)
  have h2 : F f i (j - 1) = f i + F f (i + 1) (j - 1) := F_bot_gen (f := f) (i := i) (j := j - 1) (by omega)
  rw [h1, h2]
  ring

/-- **First interval comparison of Lemma 3**: `F(i+1,j-1) F(i-1,j+1) ≤ F(i,j)²`. -/
theorem F_mul_S1 (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i j : ℤ) :
    F f (i + 1) (j - 1) * F f (i - 1) (j + 1) ≤ F f i j * F f i j := by
  rcases lt_or_ge (j - 1) (i + 1) with h | h
  · rw [F_empty h, zero_mul]
    exact mul_nonneg (F_nonneg hf _ _) (F_nonneg hf _ _)
  · have hP : F f i j = F f (i + 1) (j - 1) + f i + f j := F_split3 (f := f) (by omega)
    have hQ : F f (i - 1) (j + 1) = f (i - 1) + (F f i j + f (j + 1)) := by
      have h1 : F f (i - 1) (j + 1) = f (i - 1) + F f i (j + 1) :=
        F_bot (f := f) i (j + 1) (show i - 1 ≤ j + 1 from by omega)
      have h2 : F f i (j + 1) = F f i j + f (j + 1) := F_succ_top (f := f) (i := i) (j := j) (by omega)
      rw [h1, h2]
    have hA := F_mul_left_shift hf hlc i j
    have hB := F_mul_right_shift hf hlc (i := i) (j := j) (by omega)
    have hB' : f (j + 1) * F f (i + 1) (j - 1) ≤ f j * F f i j := by
      have hle : F f (i + 2) j ≤ F f i j := F_le hf (by omega) (le_refl _)
      have h3 := mul_le_mul_of_nonneg_left hle (hf j)
      linarith
    have expand : F f (i + 1) (j - 1) * (f (i - 1) + (F f i j + f (j + 1)))
        = f (i - 1) * F f (i + 1) (j - 1) + F f (i + 1) (j - 1) * F f i j
          + f (j + 1) * F f (i + 1) (j - 1) := by ring
    have h3 : f i * F f i j + F f (i + 1) (j - 1) * F f i j + f j * F f i j
        = F f i j * F f i j := by
      rw [hP]
      ring
    rw [hQ, expand]
    linarith [hA, hB', h3]

/-- **Second interval comparison of Lemma 3**: `F(i-1,j-1) F(i+1,j+1) ≤ F(i,j)²`. -/
theorem F_mul_S2 (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i j : ℤ) (hij : i ≤ j) :
    F f (i - 1) (j - 1) * F f (i + 1) (j + 1) ≤ F f i j * F f i j := by
  set W := F f (i + 1) (j + 1) with hW
  set P := F f i j with hPP
  have hA : f (i - 1) * W ≤ f i * P := F_mul_left_Icc hf hlc i j
  have hB : f (j + 1) * P ≤ f j * W := F_mul_right_Icc hf hlc i j
  have h1 : F f (i - 1) (j - 1) = f (i - 1) + P - f j := by
    have hb : F f (i - 1) (j - 1) = f (i - 1) + F f i (j - 1) :=
      F_bot (f := f) i (j - 1) (show i - 1 ≤ j - 1 from by omega)
    have ht : F f i j = F f i (j - 1) + f j := F_top_gen (f := f) (i := i) (j := j) (by omega)
    linarith
  have h2 : W = P - f i + f (j + 1) := by
    have hb : F f i (j + 1) = f i + F f (i + 1) (j + 1) :=
      F_bot_gen (f := f) (i := i) (j := j + 1) (by omega)
    have ht : F f i (j + 1) = F f i j + f (j + 1) := F_succ_top (f := f) (i := i) (j := j) (by omega)
    linarith
  rw [h1]
  have expand : (f (i - 1) + P - f j) * W = f (i - 1) * W + P * W - f j * W := by ring
  rw [expand]
  have h3 : f i * P + P * W - f (j + 1) * P = P * P := by
    rw [h2]
    ring
  linarith [hA, hB, h3]

/-- The descending summed log-concavity bound: `f(i-1)` times the segment `[i, j]` is at most `f i`
times the segment `[i-1, j-1]`. -/
theorem F_mul_desc (_hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i : ℤ) :
    ∀ n : ℕ, f (i - 1) * F f i (i + (n : ℤ)) ≤ f i * F f (i - 1) (i + (n : ℤ) - 1) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    have h1 : F f i i = f i := by
      rw [F, Finset.Icc_self, Finset.sum_singleton]
    have h2 : F f (i - 1) (i - 1) = f (i - 1) := by
      rw [F, Finset.Icc_self, Finset.sum_singleton]
    rw [h1, h2]
    exact le_of_eq (by ring)
  | succ n ih =>
    have htop : F f i (i + (n : ℤ) + 1) = F f i (i + (n : ℤ)) + f (i + (n : ℤ) + 1) := by
      have := F_succ_top (f := f) (i := i) (j := i + (n : ℤ)) (by omega)
      simpa using this
    have hbot : F f (i - 1) (i + (n : ℤ)) = f (i - 1) + F f i (i + (n : ℤ)) :=
      F_bot (f := f) i (i + (n : ℤ)) (by omega)
    have htop2 : F f (i - 1) (i + (n : ℤ)) = F f (i - 1) (i + (n : ℤ) - 1) + f (i + (n : ℤ)) := by
      have hh := F_succ_top (f := f) (i := i - 1) (j := i + (n : ℤ) - 1) (by omega)
      rw [show i + (n : ℤ) - 1 + 1 = i + (n : ℤ) from by ring] at hh
      exact hh
    have hstep : f (i - 1) * f (i + (n : ℤ) + 1) ≤ f i * f (i + (n : ℤ)) := by
      have h := hlc i (i + (n : ℤ) + 1) (by omega)
      rw [show i + (n : ℤ) + 1 - 1 = i + (n : ℤ) from by ring] at h
      exact h
    have hcast : i + (((n + 1 : ℕ)) : ℤ) = i + (n : ℤ) + 1 := by push_cast; ring
    have hcast2 : i + (((n + 1 : ℕ)) : ℤ) - 1 = i + (n : ℤ) := by push_cast; ring
    rw [hcast, show i + (n : ℤ) + 1 - 1 = i + (n : ℤ) from by ring, htop, htop2]
    nlinarith [hstep, ih]


/-- **The sliding bound of Lemma 4.**  `f i` times the segment `[i+1, j+1]` is at most `f (i+1)` times
the segment `[i, j]`: this is the comparison used in the manuscript's proof of Lemma 4 (4) in the
sliding regime `2k ≥ n + 2a + 2`, where the window of the truncated drops moves up by one. -/
theorem F_mul_shift (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i : ℤ) :
    ∀ n : ℕ, f i * F f (i + 1) ((i : ℤ) + 1 + (n : ℤ))
      ≤ f (i + 1) * F f i ((i : ℤ) + (n : ℤ)) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, F, Finset.Icc_self, Finset.sum_singleton]
    exact le_of_eq (mul_comm _ _)
  | succ m ih =>
    have e1 : (i : ℤ) + 1 + ((m + 1 : ℕ) : ℤ) = (i : ℤ) + 1 + (m : ℤ) + 1 := by
      push_cast; ring
    have e2 : (i : ℤ) + ((m + 1 : ℕ) : ℤ) = (i : ℤ) + (m : ℤ) + 1 := by push_cast; ring
    have h1 : F f (i + 1) ((i : ℤ) + 1 + (m : ℤ) + 1)
        = F f (i + 1) ((i : ℤ) + 1 + (m : ℤ)) + f ((i : ℤ) + 1 + (m : ℤ) + 1) := by
      refine F_succ_top (f := f) (i := i + 1) (j := (i : ℤ) + 1 + (m : ℤ)) (by omega)
    have h2 : F f i ((i : ℤ) + (m : ℤ) + 1)
        = F f i ((i : ℤ) + (m : ℤ)) + f ((i : ℤ) + (m : ℤ) + 1) := by
      refine F_succ_top (f := f) (i := i) (j := (i : ℤ) + (m : ℤ)) (by omega)
    have hstep : f i * f ((i : ℤ) + 1 + (m : ℤ) + 1)
        ≤ f (i + 1) * f ((i : ℤ) + (m : ℤ) + 1) := by
      have hh := hlc (i + 1) ((i : ℤ) + 1 + (m : ℤ) + 1) (by omega)
      rwa [show i + 1 - 1 = i from by ring,
        show (i : ℤ) + 1 + (m : ℤ) + 1 - 1 = (i : ℤ) + (m : ℤ) + 1 from by ring] at hh
    rw [e1, e2, h1, h2]
    nlinarith [ih, hstep]

/-- The sliding bound in interval form. -/
theorem F_mul_shift_Icc (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1))
    {i j : ℤ} (hij : i ≤ j) :
    f i * F f (i + 1) (j + 1) ≤ f (i + 1) * F f i j := by
  have hn : (((j - i).toNat : ℕ) : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  have h1 : (i : ℤ) + 1 + (((j - i).toNat : ℕ) : ℤ) = j + 1 := by rw [hn]; ring
  have h2 : (i : ℤ) + (((j - i).toNat : ℕ) : ℤ) = j := by rw [hn]; ring
  have h := F_mul_shift hlc i (j - i).toNat
  rw [h1, h2] at h
  exact h


/-- **The expanding bound of Lemma 4.**  `f (i-1)` times the segment `[i+1, j]` is at most `f i` times the
segment `[i, j+1]`: this is the comparison used in the manuscript's proof of Lemma 4 (4) in the expanding
regime `2k ≤ n + 2a`, where the window of the truncated drops grows at both ends. -/
theorem F_mul_left2 (hf : ∀ s, 0 ≤ f s)
    (hlc : ∀ x y : ℤ, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1)) (i j : ℤ) :
    f (i - 1) * F f (i + 1) j ≤ f i * F f i (j + 1) := by
  have h := F_mul_left_Icc hf hlc i (j - 1)
  rw [show j - 1 + 1 = j from by ring] at h
  have hle : F f i (j - 1) ≤ F f i (j + 1) := F_le hf (le_refl _) (by omega)
  have h2 := mul_le_mul_of_nonneg_left hle (hf i)
  linarith

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.F_eq_G
#print axioms KiwiLean.R229.F_le
#print axioms KiwiLean.R229.F_mul_left
#print axioms KiwiLean.R229.F_mul_left_Icc
#print axioms KiwiLean.R229.F_mul_right_Icc
#print axioms KiwiLean.R229.G_mul_right
#print axioms KiwiLean.R229.F_mul_right_Icc
#print axioms KiwiLean.R229.F_mul_left_Icc
#print axioms KiwiLean.R229.F_mul_S1
#print axioms KiwiLean.R229.F_mul_S2
#print axioms KiwiLean.R229.F_mul_desc
#print axioms KiwiLean.R229.F_mul_shift
#print axioms KiwiLean.R229.F_mul_shift_Icc
#print axioms KiwiLean.R229.F_mul_left2

end KiwiLean.R229
