module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact triangular-number coefficient convolution for Audit 1.1. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset PowerSeries

def triangular (u : ℕ) : ℕ := u*(u+1)/2

@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

theorem triangular_ge_self (u : ℕ) : u ≤ triangular u := by
  unfold triangular
  by_cases h : u = 0
  · simp [h]
  have hn : u ≤ u*u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  rw [Nat.mul_add, Nat.mul_one]
  omega

def triangularPairs (n : ℕ) : Finset (ℕ×ℕ) :=
  (range (n+1) ×ˢ range (n+1)).filter
    fun a => triangular a.1 + triangular a.2 ≤ n

@[simp] theorem mem_triangularPairs {n : ℕ} {a : ℕ×ℕ} :
    a ∈ triangularPairs n ↔ triangular a.1 + triangular a.2 ≤ n := by
  simp only [triangularPairs, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun h => ⟨⟨by have := triangular_ge_self a.1; omega,
    by have := triangular_ge_self a.2; omega⟩, h⟩⟩

def triSeries : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ u ∈ range (n+1), if triangular u = n then 1 else 0

theorem triSeries_coeff (n : ℕ) :
    PowerSeries.coeff n triSeries = ∑ u ∈ range (n+1), if triangular u = n then 1 else 0 :=
  PowerSeries.coeff_mk _ _

private theorem triSeries_coeff_at {n b : ℕ} (hb : n ≤ b) :
    PowerSeries.coeff n triSeries = ∑ u ∈ range (b+1), if triangular u = n then 1 else 0 := by
  rw [triSeries_coeff]
  apply sum_subset (range_subset_range.mpr (by omega))
  intro u _ hu
  have ht : triangular u ≠ n := by
    have := triangular_ge_self u
    simp only [mem_range] at hu
    omega
  simp [ht]

theorem triSeries_mul_coeff (R : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (triSeries * R) = ∑ u ∈ range (n+1),
      if triangular u ≤ n then PowerSeries.coeff (n-triangular u) R else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ range (n+1), ∑ u ∈ range (n+1),
        if triangular u = k then PowerSeries.coeff (n-k) R else 0 := by
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      rw [triSeries_coeff_at hk', sum_mul]
      apply sum_congr rfl
      intro u _
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff]

private theorem triSeries_mul_coeff_at (R : ℚ⟦X⟧) {n b : ℕ} (hb : n ≤ b) :
    PowerSeries.coeff n (triSeries * R) = ∑ u ∈ range (b+1),
      if triangular u ≤ n then PowerSeries.coeff (n-triangular u) R else 0 := by
  rw [triSeries_mul_coeff]
  apply sum_subset (range_subset_range.mpr (by omega))
  intro u _ hu
  have ht : ¬triangular u ≤ n := by
    have := triangular_ge_self u
    simp only [mem_range] at hu
    omega
  simp [ht]

/-- The coefficients of the square of the triangular series times any residual
series are the finite convolution over ordered pairs of triangular numbers. -/
theorem triSeries_sq_mul_coeff (R : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (triSeries^2 * R) =
      ∑ a ∈ triangularPairs n, PowerSeries.coeff (n-triangular a.1-triangular a.2) R := by
  rw [pow_two, mul_assoc, triSeries_mul_coeff, triangularPairs, sum_filter, sum_product]
  apply sum_congr rfl
  intro u _
  by_cases hu : triangular u ≤ n
  · rw [ite_eq_left hu, triSeries_mul_coeff_at R (Nat.sub_le _ _)]
    apply sum_congr rfl
    intro v _
    simp only [show (triangular v ≤ n-triangular u) ↔ (triangular u+triangular v ≤ n) by omega]
  · rw [ite_eq_right hu]
    symm
    apply sum_eq_zero
    intro v _
    rw [ite_eq_right (by omega : ¬triangular u+triangular v ≤ n)]

/-- A linear bound for the number of ordered triangular pairs contributing to a coefficient. -/
theorem card_triangularPairs_le {n : ℕ} (hn : 1 ≤ n) : (triangularPairs n).card ≤ 6*n := by
  let s := (range (n+1)).filter fun k => triangular k ≤ n
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let k := s.max' hs
  have hk : triangular k ≤ n := (mem_filter.mp (s.max'_mem hs)).2
  have hle (u : ℕ) (hu : triangular u ≤ n) : u ≤ k := by
    have hmem : u ∈ s := mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((triangular_ge_self u).trans hu)), hu⟩
    exact s.le_max' u hmem
  have hsub : triangularPairs n ⊆ range (k+1) ×ˢ range (k+1) := by
    intro a ha
    have hsum := mem_triangularPairs.mp ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle a.1 (by omega))),
      mem_range.mpr (Nat.lt_succ_of_le (hle a.2 (by omega)))⟩
  have hcard := card_le_card hsub
  simp only [card_product, card_range] at hcard
  apply hcard.trans
  by_cases hk0 : k = 0
  · simpa only [hk0, zero_add, one_mul] using (show 1 ≤ 6*n by omega)
  have hp : k*(k+1) ≤ 2*n+1 := by
    unfold triangular at hk
    omega
  have hmul := Nat.mul_le_mul_right (k+1) (show k+1 ≤ 2*k by omega)
  nlinarith only [hp, hmul, hn]

end KiwiLean.Audit1_1

#print axioms KiwiLean.Audit1_1.triSeries_sq_mul_coeff
#print axioms KiwiLean.Audit1_1.card_triangularPairs_le
