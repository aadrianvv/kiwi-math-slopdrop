module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R402 §4: from the mixed-stratum sum to the rank contradiction

At fixed l, a complete block of s+1 contributes s; the last incomplete
block contributes the remainder. Weight by l+1, and bound the discarded
indices l < s-1 by (l+1)M. The final binomial comparison uses the exact
factorization in the manuscript.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KiwiLean.R402.MixedJetRankArithmetic

/-- The fixed-l tail, where m = M-l. The last summand is zero if the remainder is zero. -/
def stratumTail (s m : ℕ) : ℕ :=
  ∑ i ∈ range (m / (s + 1) + 1), min s (m - (s + 1) * i)

theorem positive_stratum_is_in_tail {s m i : ℕ} (positive : 0 < m - (s + 1) * i) :
    i ∈ range (m / (s + 1) + 1) := by
  rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos s), mul_comm]
  exact le_of_lt (Nat.lt_of_sub_pos positive)

/-- Identify the complete blocks and the one remainder, preserving the last zero case. -/
theorem stratumTail_eq (s m : ℕ) : stratumTail s m = m - m / (s + 1) := by
  let q := m / (s + 1)
  let r := m % (s + 1)
  have m_split : r + (s + 1) * q = m := Nat.mod_add_div _ _
  have remainder : r ≤ s := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos s))
  have full : ∀ i ∈ range q, min s (m - (s + 1) * i) = s := by
    intro i hi
    rw [mem_range] at hi
    have step := Nat.mul_le_mul_left (s + 1) (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at step
    exact min_eq_left (by omega)
  have last : min s (m - (s + 1) * q) = r := by
    rw [show m - (s + 1) * q = r by omega, min_eq_right remainder]
  change (∑ i ∈ range (q + 1), min s (m - (s + 1) * i)) = m - q
  have sum_full : (∑ i ∈ range q, min s (m - (s + 1) * i)) = s * q := by
    rw [sum_congr rfl full, sum_const, card_range, nsmul_eq_mul, Nat.mul_comm]
    rfl
  rw [sum_range_succ, sum_full, last]
  rw [Nat.add_mul, one_mul] at m_split
  omega

/-- In the manuscript n=l+2r and r=i+1. Nonnegative d is equivalent to the cutoff
used in the tail, and d+1 is exactly its uncapped summand. -/
theorem stratum_degree_width {M s l i : ℕ} (s_pos : 0 < s) :
    let n := l + 2 * (i + 1)
    let penalty := (s - 1) * (i + 1)
    ((n + penalty ≤ M + s) ↔ l + (s + 1) * i < M) ∧
      (n + penalty ≤ M + s → (M + s - n - penalty) + 1 = M - l - (s + 1) * i) := by
  dsimp
  have index : 2 * (i + 1) + (s - 1) * (i + 1) = (s + 1) * i + (s + 1) := by
    rw [← Nat.add_mul, show 2 + (s - 1) = s + 1 by omega, Nat.mul_succ]
  omega

/-- No positive summand selected by the manuscript has n = l+2r above k.
The zero-based counter i in stratumTail is r-1. -/
theorem mixed_index_le {k b s l i : ℕ} (s_pos : 0 < s) (s_le : s ≤ b)
    (positive : l + (s + 1) * i < k - b) :
    l + 2 * (i + 1) ≤ k := by
  have step := Nat.mul_le_mul_right i (show 2 ≤ s + 1 by omega)
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem stratumTail_half {s : ℕ} (positive : 0 < s) (m : ℕ) :
    m ≤ 2 * stratumTail s m := by
  rw [stratumTail_eq]
  have h := Nat.mod_add_div m (s + 1)
  have step := Nat.mul_le_mul_right (m / (s + 1)) (show 2 ≤ s + 1 by omega)
  omega

/-- Sum of the rank contributions at all surviving degrees l. -/
def mixedTailRank (M s : ℕ) : ℕ :=
  ∑ l ∈ Ico (s - 1) M, (l + 1) * stratumTail s (M - l)

theorem mixedTailRank_eq (M s : ℕ) :
    mixedTailRank M s =
      ∑ l ∈ Ico (s - 1) M, (l + 1) * (M - l - (M - l) / (s + 1)) := by
  simp only [mixedTailRank, stratumTail_eq]

private theorem sum_weights (m : ℕ) : (∑ l ∈ range m, (l + 1)) = (m + 1).choose 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' (m + 1) 1,
      Nat.choose_one_right, Nat.add_comm]

/-- Convolution of the two ramps, or the hockey-stick count of triples. -/
theorem weighted_ramp_sum (M : ℕ) :
    (∑ l ∈ range M, (l + 1) * (M - l)) = (M + 2).choose 3 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show M.succ + 2 = (M + 2) + 1 by omega, Nat.choose_succ_succ' (M + 2) 2,
      ← ih, ← sum_weights (M + 1)]
    rw [sum_range_succ (f := fun l : ℕ => (l + 1) * (M + 1 - l))]
    have ramp :
        (∑ l ∈ range M, (l + 1) * (M + 1 - l)) =
          (∑ l ∈ range M, (l + 1) * (M - l)) + ∑ l ∈ range M, (l + 1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      rw [show M + 1 - l = (M - l) + 1 by omega, Nat.mul_add, Nat.mul_one]
    rw [ramp, show M + 1 - M = 1 by omega, Nat.mul_one,
      sum_range_succ (f := fun l : ℕ => l + 1)]
    omega

/-- The doubled S₁ estimate, written without truncated subtraction on its right. -/
theorem mixedTailRank_lower {M s : ℕ} (positive : 0 < s) (enough : s - 1 ≤ M) :
    (M + 2).choose 3 ≤ 2 * mixedTailRank M s + M * s.choose 2 := by
  let weight := fun l : ℕ => (l + 1) * (M - l)
  have split :
      (∑ l ∈ range (s - 1), weight l) + (∑ l ∈ Ico (s - 1) M, weight l) =
        (M + 2).choose 3 := by
    rw [sum_range_add_sum_Ico _ enough]
    exact weighted_ramp_sum M
  have discarded :
      (∑ l ∈ range (s - 1), weight l) ≤ M * s.choose 2 := calc
    _ ≤ ∑ l ∈ range (s - 1), (l + 1) * M :=
      sum_le_sum fun l _ => Nat.mul_le_mul_left (l + 1) (Nat.sub_le M l)
    _ = _ := by rw [← sum_mul, sum_weights, show s - 1 + 1 = s by omega, Nat.mul_comm]
  have kept : (∑ l ∈ Ico (s - 1) M, weight l) ≤ 2 * mixedTailRank M s := by
    rw [mixedTailRank, mul_sum]
    apply sum_le_sum
    intro l _
    dsimp only [weight]
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left (l + 1) (stratumTail_half positive _)
  omega

private theorem choose_three_add_le (x a u : ℕ) (bound : x + a ≤ u + 1) :
    (x + a).choose 3 ≤ x.choose 3 + a * u.choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show x + a.succ = (x + a) + 1 by omega, Nat.choose_succ_succ' (x + a) 2,
      Nat.add_mul, Nat.one_mul]
    have previous := ih (by omega)
    have step := Nat.choose_le_choose 2 (show x + a ≤ u by omega)
    change (x + a).choose 2 + (x + a).choose 3 ≤ _
    omega

private theorem twice_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  cases a with
  | zero => rfl
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simpa [Nat.succ_eq_add_one, Nat.mul_comm] using h.symm

/-- Eq.(6) makes the exact factorization of the final doubled loss nonnegative. -/
private theorem scaled_binomial_comparison (k b : ℤ) (positive : 1 ≤ b) (small : 4 * b < k + 2) :
    (b + 1) * (k + 2) * (k + 1) + k * b * (b - 1) ≤ 2 * ((k + 2) * b * (k - b + 2)) := by
  have first : 0 ≤ k * (k - 3 * b + 1) := mul_nonneg (by omega) (by omega)
  have second : 0 ≤ 2 * (k - 2 * b + 1) := mul_nonneg (by decide) (by omega)
  have factor : 0 ≤ (k + 2) * (k - 2 * b + 1) - k * b := by nlinarith only [first, second]
  have gain := mul_nonneg (show 0 ≤ b - 1 by omega) factor
  calc
    _ ≤ (b + 1) * (k + 2) * (k + 1) + k * b * (b - 1) +
        (b - 1) * ((k + 2) * (k - 2 * b + 1) - k * b) :=
      le_add_of_nonneg_right gain
    _ = _ := by ring

/-- The exact binomial comparison on twice the pure rank plus twice S₁. -/
theorem combined_rank_lower {k b s : ℕ} (positive : 0 < s) (roots : s ≤ b)
    (small : 4 * b < k + 2) :
    (k + 3).choose 3 ≤ (k + 2) * b * (k - b + 2) + 2 * mixedTailRank (k - b) s := by
  have b_le : b ≤ k := by omega
  have enough : s - 1 ≤ k - b := by omega
  have choose_loss : (k + 3).choose 3 ≤ (k - b + 2).choose 3 + (b + 1) * (k + 2).choose 2 := by
    have calc_loss := choose_three_add_le (k - b + 2) (b + 1) (k + 2) (by omega)
    rwa [show (k - b + 2) + (b + 1) = k + 3 by omega] at calc_loss
  have root_loss : (k - b) * s.choose 2 ≤ k * b.choose 2 :=
    Nat.mul_le_mul (Nat.sub_le k b) (Nat.choose_le_choose 2 roots)
  have main_loss : (b + 1) * (k + 2).choose 2 + k * b.choose 2 ≤
      (k + 2) * b * (k - b + 2) := by
    suffices doubled : 2 * ((b + 1) * (k + 2).choose 2 + k * b.choose 2) ≤
        2 * ((k + 2) * b * (k - b + 2)) by omega
    rw [Nat.mul_add, Nat.mul_left_comm 2 (b + 1), Nat.mul_left_comm 2 k,
      twice_choose_two, twice_choose_two, show k + 2 - 1 = k + 1 by omega]
    have b_pos : 1 ≤ b := by omega
    have z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast b_pos
    have z_small : 4 * (b : ℤ) < (k : ℤ) + 2 := by exact_mod_cast small
    have comparison := scaled_binomial_comparison (k : ℤ) (b : ℤ) z z_small
    have cast₁ : ((k - b : ℕ) : ℤ) = (k : ℤ) - (b : ℤ) := Int.ofNat_sub b_le
    have cast₂ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub b_pos
    apply Int.ofNat_le.mp
    push_cast
    rw [cast₁, cast₂]
    simpa only [mul_assoc] using comparison
  have mixed := mixedTailRank_lower positive enough
  omega

/-- The contradiction when the geometric rank construction has supplied the two counts
and Eq.(2) has supplied its strict upper bound. -/
theorem dominant_rank_contradiction {k b s R pure : ℕ} (positive : 0 < s) (roots : s ≤ b)
    (small : 4 * b < k + 2) (pure_count : (k + 2) * b * (k - b + 2) ≤ 2 * pure)
    (additive_rank : pure + mixedTailRank (k - b) s ≤ R)
    (strict_upper : 2 * R < (k + 3).choose 3) : False := by
  have lower := combined_rank_lower positive roots small
  omega

end KiwiLean.R402.MixedJetRankArithmetic
