module

public import KiwiLean.Audit1_1Core

import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Integer recurrences for the exact finite coefficient replay. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset PowerSeries
open scoped BigOperators

/-- Integer coefficient of the triangular generating series. -/
def triangularIndicator (n : ℕ) : ℤ :=
  ∑ u ∈ range (n+1), if triangular u = n then 1 else 0

/-- Integer coefficient of the square of the triangular generating series. -/
def triangularSquare (n : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), triangularIndicator i * triangularIndicator (n-i)

/-- Multiply a coefficient sequence by `1 - X^d`. -/
def numUpdate (d : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n - if d ≤ n then f (n-d) else 0

/-- The coefficient recurrence for multiplying by the geometric series of step `d`. -/
def denUpdate (d : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n + if 0 < d ∧ d ≤ n then denUpdate d f (n-d) else 0
termination_by n
decreasing_by omega

/-- The integer coefficient sequence of the product at summand index `j`. -/
def finiteRow : ℕ → ℕ → ℤ
  | 0 => denUpdate 2 triangularSquare
  | j+1 =>
      denUpdate (2*j+4) (denUpdate (2*j+2)
        (numUpdate (2*j+1) (numUpdate (2*j+1) (finiteRow j))))

/-- Sum the shifted rows whose shift is at most the requested coefficient index. -/
def finiteCoeff (m n : ℕ) : ℤ :=
  ∑ j ∈ range (n+1),
    if (2*j+1)*m ≤ n then finiteRow j (n-(2*j+1)*m) else 0

private theorem coeff_triSeries_int (n : ℕ) :
    coeff n triSeries = (triangularIndicator n : ℚ) := by
  rw [triSeries_coeff, triangularIndicator, Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  split <;> simp

private theorem coeff_triSeries_square_int (n : ℕ) :
    coeff n (triSeries^2) = (triangularSquare n : ℚ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, triangularSquare]
  simp only [Int.cast_sum, Int.cast_mul, coeff_triSeries_int, Nat.succ_eq_add_one]

private theorem coeff_num_mul (P : ℚ⟦X⟧) (f : ℕ → ℤ)
    (h : ∀ n, coeff n P = (f n : ℚ)) (d n : ℕ) :
    coeff n (P * (1-X^d)) = (numUpdate d f n : ℚ) := by
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', h, numUpdate, Int.cast_sub]
  split <;> simp

private theorem coeff_den_mul (P : ℚ⟦X⟧) (f : ℕ → ℤ)
    (h : ∀ n, coeff n P = (f n : ℚ)) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n (P * geom d) = (denUpdate d f n : ℚ) := by
  have heq : (P * geom d) * (1-X^d) = P := by
    rw [mul_assoc, geom_mul_factor hd, mul_one]
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hc := congrArg (coeff n) heq
      simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow'] at hc
      rw [sub_eq_iff_eq_add] at hc
      rw [hc, h, denUpdate, Int.cast_add]
      by_cases hn : d ≤ n
      · simp only [hn, hd, and_self, ite_true]
        rw [ih _ (by omega)]
      · simp [hn]

private theorem coeff_normalizedF_int (j : ℕ) :
    ∀ n, coeff n (normalizedF j) = (finiteRow j n : ℚ) := by
  induction j with
  | zero =>
      exact coeff_den_mul _ _ coeff_triSeries_square_int (by decide : 0 < 2)
  | succ j ih =>
      intro n
      have hstep : normalizedF (j+1) =
          (((normalizedF j * (1-X^(2*j+1))) * (1-X^(2*j+1))) *
              geom (2*j+2)) * geom (2*j+4) := by
        simp only [normalizedF, rSeries, pow_two, mul_assoc]
      rw [hstep]
      exact coeff_den_mul _ _
        (coeff_den_mul _ _ (coeff_num_mul _ _ (coeff_num_mul _ _ ih _) _)
          (by omega : 0 < 2*j+2)) (by omega : 0 < 2*j+4) n

/-- The integer recurrence computes the coefficients of the actual normalized series. -/
theorem normalizedCoeff_eq_finiteCoeff (m n : ℕ) :
    normalizedCoeff m n = (finiteCoeff m n : ℚ) := by
  rw [normalizedCoeff, finiteCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  split <;> simp [coeff_normalizedF_int]

/-- The only external finite premise. Each eligible multiplicity has a degree
at most 60000 where the integer coefficient recurrence returns a negative value. -/
def FiniteWitnessCheck : Prop :=
  ∀ m, 5 ≤ m → m < 10000 → ∃ n ≤ 60000, finiteCoeff m n < 0

/-- The finite integer replay supplies a negative normalized coefficient. -/
theorem normalizedCoeff_negative_finite (hcheck : FiniteWitnessCheck)
    {m : ℕ} (hm : 5 ≤ m) (hm' : m < 10000) :
    ∃ n, normalizedCoeff m n < 0 := by
  obtain ⟨n, _, hn⟩ := hcheck m hm hm'
  refine ⟨n, ?_⟩
  rw [normalizedCoeff_eq_finiteCoeff]
  exact_mod_cast hn

#print axioms normalizedCoeff_eq_finiteCoeff
#print axioms normalizedCoeff_negative_finite

end KiwiLean.Audit1_1
