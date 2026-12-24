module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A geometric majorant for the first-moment estimate on random subsets. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

private lemma choose_weight (n k s : ℕ) (hn : 0 < n) :
    (n.choose k : ℝ) * ((s:ℝ)/n)^k ≤ (3:ℝ)^s := by
  by_cases hk : k ≤ n
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ((s:ℝ)/n + 1)^n := by
        rw [add_pow, mul_comm]
        simpa only [one_pow, mul_one] using single_le_sum
          (f := fun i ↦ ((s:ℝ)/n)^i * 1^(n-i) * (n.choose i : ℝ))
          (s := range (n+1)) (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_iff.mpr hk))
      _ ≤ Real.exp ((s:ℝ)/n)^n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 ^ s := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne', mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk), Nat.cast_zero, zero_mul]
    positivity

variable {N m r L : ℕ}

private lemma size_weight (hr : 3 ≤ r) (hN : 0 < N) (hm : 0 < m)
    (hsize : 32 * m * L^(r-2) ≤ N^(r-1)) {s : ℕ} (hs : s ≤ L) :
    ((s:ℝ)/N)^(r-1) ≤ (s:ℝ)/m * (1/32) := by
  have hc : (32:ℝ) * m * (s:ℝ)^(r-2) ≤ (N:ℝ)^(r-1) := by
    exact_mod_cast (Nat.mul_le_mul_left (32*m) (Nat.pow_le_pow_left hs (r-2))).trans hsize
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [div_pow, show (s:ℝ)^(r-1) = (s:ℝ)^(r-2) * s by
    rw [← pow_succ, show r-2+1=r-1 by omega]]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) s)]

private lemma sparse_term (hr : 3 ≤ r) (hrP : r ≤ N)
    (hsize : 32 * m * L^(r-2) ≤ N^(r-1)) {s : ℕ} (hs : s ≤ L) :
    (N.choose s : ℝ) * m.choose (s+1) * ((s:ℝ)/N)^(r*(s+1)) ≤ (1/2:ℝ)^(s+1) := by
  by_cases h : s ≤ N
  swap
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul, zero_mul]
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  have hN : 0 < N := by omega
  have hs' : (s:ℝ)/N ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr h)
  have hc : (N.choose s : ℝ) * ((s:ℝ)/N)^(s+1) ≤ 3^s :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hs' (Nat.le_succ s))
      (by positivity)).trans (choose_weight _ _ _ hN)
  have hd : (m.choose (s+1) : ℝ) * (((s:ℝ)/N)^(r-1))^(s+1) ≤
      3^s * (1/32:ℝ)^(s+1) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (size_weight hr hN hm hsize hs) _) (by positivity)) ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (choose_weight _ _ _ hm) (by positivity)
  have hmul := mul_le_mul hc hd (by positivity) (by positivity)
  have he : r*(s+1) = s+1 + (r-1)*(s+1) := by
    rw [← one_add_mul, Nat.add_sub_of_le (by omega : 1 ≤ r)]
  rw [he, pow_add, pow_mul, mul_mul_mul_comm]
  refine hmul.trans ?_
  rw [← mul_assoc, ← mul_pow, pow_succ, ← mul_assoc, ← mul_pow, pow_succ]
  apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    (by norm_num) (by positivity)

theorem sparse_sum (hr : 3 ≤ r) (hrP : r ≤ N)
    (hsize : 32 * m * L^(r-2) ≤ N^(r-1)) :
    (∑ s ∈ range (L+1), (N.choose s : ℝ) * m.choose (s+1) * ((s:ℝ)/N)^(r*(s+1))) < 1 := by
  have he (k : ℕ) : (∑ s ∈ range k, (1/2:ℝ)^(s+1)) + (1/2:ℝ)^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  refine lt_of_le_of_lt (sum_le_sum fun s hs ↦
    sparse_term hr hrP hsize (Nat.lt_succ_iff.mp (mem_range.mp hs))) ?_
  linarith only [he (L+1), show 0 < (1/2:ℝ)^(L+1) by positivity]

end KiwiLean.P16a
