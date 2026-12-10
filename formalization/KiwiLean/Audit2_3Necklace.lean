module

public import KiwiLean.Audit2_3WeightCount
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The arithmetic of the degree-six aperiodic-necklace count. -/

@[expose] public section

namespace KiwiLean.Audit2_3

open Finset
open scoped ArithmeticFunction.Moebius

/-- The value one flags a variable count indivisible by the given number. -/
def necklaceFlag (k n : ℕ) : ℕ := if k ∣ n then 0 else 1

/-- The color-class charge, in the normalization by 144. -/
def necklaceCharge (n : ℕ) : ℕ :=
  necklaceFlag 2 n * (6 * n.choose 2 + 21 * n) + 8 * necklaceFlag 3 n * n +
    24 * necklaceFlag 2 n * necklaceFlag 3 n

/-- Numerator in the Möbius formula for aperiodic binary necklaces. -/
def necklaceNumerator (n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd 6 n).divisors, μ d * (((n+6)/d).choose (6/d) : ℤ)

/-- The integer quotient in the Möbius formula for aperiodic necklaces with six beads of one color. -/
def L2 (n : ℕ) : ℤ := necklaceNumerator n / ((n : ℤ)+6)

private theorem choose_product_cast (n k : ℕ) :
    (k.factorial : ℤ) * (n.choose k : ℤ) =
      ∏ i ∈ range k, ((n : ℤ) - i) := by
  by_cases hn : k ≤ n
  · have h := congrArg (Nat.cast : ℕ → ℤ) ((Nat.descFactorial_eq_prod_range n k).symm.trans
      (Nat.descFactorial_eq_factorial_mul_choose n k))
    rw [Nat.cast_mul, Nat.cast_prod] at h
    rw [← h]
    exact prod_congr rfl fun i hi => Nat.cast_sub ((Nat.le_of_lt (mem_range.mp hi)).trans hn)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    symm
    exact prod_eq_zero (mem_range.mpr (by omega : n < k)) (sub_self (n : ℤ))

private theorem weight_polynomial_cast (n : ℕ) :
    5 * (quinticWeightPolynomial n : ℤ) =
      ((n : ℤ)+1)*(n+2)*(n+3)*(n+4)*(n+5)
        - 15*(n+2)*(n+4) - 40*(n+3) + 120 := by
  have h2 := choose_product_cast n 2
  have h3 := choose_product_cast n 3
  have h4 := choose_product_cast n 4
  have h5 := choose_product_cast n 5
  norm_num [prod_range_succ, Nat.factorial] at h2 h3 h4 h5
  push_cast [quinticWeightPolynomial]
  linear_combination 585*h2 + 200*h3 + 25*h4 + h5

private theorem term_one (n : ℕ) :
    720 * ((n+6).choose 6 : ℤ) =
      ((n : ℤ)+6) * (((n : ℤ)+1)*(n+2)*(n+3)*(n+4)*(n+5)) := by
  have h := choose_product_cast (n+6) 6
  norm_num [prod_range_succ, Nat.factorial] at h
  linear_combination h

private theorem term_two {n : ℕ} (hn : 2 ∣ n) :
    720 * (((n+6)/2).choose 3 : ℤ) = ((n : ℤ)+6) * (15*(n+2)*(n+4)) := by
  let d := (n+6)/2
  have hd := Nat.div_mul_cancel (Nat.dvd_add hn (by decide : 2 ∣ 6))
  change d * 2 = n+6 at hd
  have hdZ : (d : ℤ)*2=(n:ℤ)+6 := by exact_mod_cast hd
  have hnZ : (n:ℤ)=2*(d:ℤ)-6 := by omega
  change 720 * (d.choose 3 : ℤ) = _
  rw [hnZ]
  have h := choose_product_cast d 3
  norm_num [prod_range_succ, Nat.factorial] at h
  linear_combination 120*h

private theorem term_three {n : ℕ} (hn : 3 ∣ n) :
    720 * (((n+6)/3).choose 2 : ℤ) = ((n : ℤ)+6) * (40*(n+3)) := by
  let d := (n+6)/3
  have hd := Nat.div_mul_cancel (Nat.dvd_add hn (by decide : 3 ∣ 6))
  change d * 3 = n+6 at hd
  have hdZ : (d : ℤ)*3=(n:ℤ)+6 := by exact_mod_cast hd
  have hnZ : (n:ℤ)=3*(d:ℤ)-6 := by omega
  change 720 * (d.choose 2 : ℤ) = _
  rw [hnZ]
  have h := choose_product_cast d 2
  norm_num [prod_range_succ, Nat.factorial] at h
  linear_combination 360*h

private theorem term_six {n : ℕ} (hn : 6 ∣ n) :
    720 * (((n+6)/6).choose 1 : ℤ) = ((n : ℤ)+6) * 120 := by
  rw [Nat.choose_one_right]
  have hd := Nat.div_mul_cancel (Nat.dvd_add hn (by decide : 6 ∣ 6))
  have hdZ : (((n+6)/6 : ℕ) : ℤ)*6=(n:ℤ)+6 := by exact_mod_cast hd
  linarith

private theorem divisor_six (n : ℕ) : 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n :=
  ⟨fun h => ⟨(by decide : 2 ∣ 6).trans h, (by decide : 3 ∣ 6).trans h⟩,
    fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h.1 h.2⟩

private theorem necklaceNumerator_expanded (n : ℕ) :
    necklaceNumerator n = ((n+6).choose 6 : ℤ) -
      (if 2 ∣ n then (((n+6)/2).choose 3 : ℤ) else 0) -
      (if 3 ∣ n then (((n+6)/3).choose 2 : ℤ) else 0) +
      (if 6 ∣ n then (((n+6)/6).choose 1 : ℤ) else 0) := by
  have h : (Nat.gcd 6 n).divisors = (6 : ℕ).divisors.filter (· ∣ n) := by
    ext i
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hp := (Nat.gcd_pos_of_pos_left n (by decide : 0 < 6)).ne'
    simp [hp]
  have h6 : (6 : ℕ).divisors = ({1, 2, 3, 6} : Finset ℕ) := by decide
  have hm1 : μ 1 = 1 := ArithmeticFunction.isMultiplicative_moebius.map_one
  have hm2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hm3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hm6 : μ 6 = 1 := by
    rw [show 6 = 2*3 by decide, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 2 3), hm2, hm3]
    decide
  rw [necklaceNumerator, h, h6, sum_filter, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;>
    simp [hm1, hm2, hm3, hm6, divisor_six n, h2, h3, sub_eq_add_neg, add_assoc]

private theorem numerator_scaled (n : ℕ) :
    720 * necklaceNumerator n =
      ((n : ℤ)+6) * (5*(quinticWeightPolynomial n : ℤ) + 5*(necklaceCharge n : ℤ)) := by
  have ha := term_one n
  have hw := weight_polynomial_cast n
  have hc := choose_product_cast n 2
  norm_num [prod_range_succ, Nat.factorial] at hc
  rw [necklaceNumerator_expanded]
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n
  · have h6 := (divisor_six n).mpr ⟨h2,h3⟩
    simp only [h2, h3, h6, ite_true, necklaceCharge, necklaceFlag,
      zero_mul, mul_zero, add_zero, Nat.cast_zero, hw]
    linear_combination ha - term_two h2 - term_three h3 + term_six h6
  · have h6 : ¬ 6 ∣ n := fun h => h3 ((divisor_six n).mp h).2
    simp [h2,h3,h6,necklaceCharge,necklaceFlag,hw]
    linear_combination ha - term_two h2
  · have h6 : ¬ 6 ∣ n := fun h => h2 ((divisor_six n).mp h).1
    simp [h2,h3,h6,necklaceCharge,necklaceFlag,hw]
    linear_combination ha - term_three h3 - 15*((n:ℤ)+6)*hc
  · have h6 : ¬ 6 ∣ n := fun h => h2 ((divisor_six n).mp h).1
    simp [h2,h3,h6,necklaceCharge,necklaceFlag,hw]
    linear_combination ha - 15*((n:ℤ)+6)*hc

/-- The normalized weight identity makes the necklace division exact. -/
theorem necklaceNumerator_eq_mul_of_weighted_count {n T : ℕ}
    (h : 144*T = quinticWeightPolynomial n + necklaceCharge n) :
    (T : ℤ) * ((n : ℤ) + 6) = necklaceNumerator n := by
  have hZ : 144*(T:ℤ) = (quinticWeightPolynomial n : ℤ) + (necklaceCharge n : ℤ) := by
    exact_mod_cast h
  have hn := numerator_scaled n
  rw [show 5*(quinticWeightPolynomial n : ℤ) + 5*(necklaceCharge n : ℤ) =
      720*(T:ℤ) by linarith] at hn
  apply mul_left_cancel₀ (show (720 : ℤ) ≠ 0 by decide)
  linear_combination -hn

/-- The exact normalized color-class weight identity implies the Möbius necklace formula. -/
theorem necklace_eq_of_weighted_count {n T : ℕ}
    (h : 144*T = quinticWeightPolynomial n + necklaceCharge n) :
    (T : ℤ) = L2 n := by
  have hm := necklaceNumerator_eq_mul_of_weighted_count h
  rw [mul_comm] at hm
  exact Int.eq_ediv_of_mul_eq_right (by positivity) hm

#print axioms necklaceNumerator_eq_mul_of_weighted_count
#print axioms necklace_eq_of_weighted_count

end KiwiLean.Audit2_3
