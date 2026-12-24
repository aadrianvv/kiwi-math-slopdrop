import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# R209 §4: the prime for the low-LCS template table

Apply Bertrand at one more than the integer cube root of \(p\).
The lower cube bound gives enough field triples, and the upper
bound gives both the score threshold and enough template slots.
-/

set_option autoImplicit false

namespace KiwiLean.R209

private theorem twice_succ_le_quad {q : ℕ} (positive : 0 < q) : 2 * (q + 1) ≤ 4 * q := by omega

private theorem enough_table_slots_of_square {p q r t : ℕ} (tPositive : 0 < t)
    (paid : 380 * t ≤ q ^ 2) (qCubed : q ^ 3 ≤ p) (rUpper : r ≤ 4 * q) :
    95 * r ≤ p / t := by
  apply (Nat.le_div_iff_mul_le tPositive).mpr
  calc
    95 * r * t ≤ (95 * (4 * q)) * t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rUpper)
    _ = q * (380 * t) := by ring
    _ ≤ q * q ^ 2 := Nat.mul_le_mul_left q paid
    _ = q ^ 3 := by ring
    _ ≤ p := qCubed

private theorem enough_table_slots {p q r : ℕ} (qMid : (2 : ℕ) ^ 20 ≤ q)
    (qCubed : q ^ 3 ≤ p) (rUpper : r ≤ 4 * q) : 95 * r ≤ p / (2 ^ 30) := by
  have paid : 380 * ((2 : ℕ) ^ 30) ≤ q ^ 2 := by
    calc
      _ ≤ (2 : ℕ) ^ 10 * (2 : ℕ) ^ 30 := Nat.mul_le_mul_right _ (by decide : 380 ≤ (2 : ℕ) ^ 10)
      _ = (2 : ℕ) ^ 40 := (pow_add (2 : ℕ) 10 30).symm
      _ = ((2 : ℕ) ^ 20) ^ (2 : ℕ) := pow_mul (2 : ℕ) 20 2
      _ ≤ _ := Nat.pow_le_pow_left qMid 2
  exact enough_table_slots_of_square (pow_pos (by decide : 0 < (2 : ℕ)) 30) paid qCubed rUpper

private theorem cast_le_cuberoot {p q : ℕ} (qCubed : q ^ 3 ≤ p) :
    (q : ℝ) ≤ (p : ℝ) ^ (1 / 3 : ℝ) := by
  have qCast : (q : ℝ) ^ (3 : ℕ) ≤ (p : ℝ) := by exact_mod_cast qCubed
  calc
    _ = ((q : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q) 3]
      rw [show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg q) _) qCast (by norm_num)

private theorem exists_template_table_prime_from_floor {p q : ℕ}
    (qLarge : (2 : ℕ) ^ 170 ≤ q) (qCubed : q ^ 3 ≤ p) (nextCube : p < (q + 1) ^ 3) :
    ∃ r : ℕ, r.Prime ∧ (2 : ℕ) ^ 170 ≤ r ∧ p ≤ r ^ 3 ∧
      95 * r ≤ p / (2 ^ 30) ∧ (r : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 3 : ℝ) := by
  have twoPositive : 0 < (2 : ℕ) := by decide
  have qPositive : 0 < q := (pow_pos twoPositive 170).trans_le qLarge
  obtain ⟨r, prime, lower, upper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (q + 1) (Nat.succ_ne_zero q)
  have rLarge : (2 : ℕ) ^ 170 ≤ r := qLarge.trans ((Nat.lt_succ_self q).trans lower).le
  have enoughLetters : p ≤ r ^ 3 := nextCube.le.trans (Nat.pow_le_pow_left lower.le 3)
  have rUpper : r ≤ 4 * q := upper.trans (twice_succ_le_quad qPositive)
  have qMid : (2 : ℕ) ^ 20 ≤ q :=
    (Nat.pow_le_pow_right twoPositive (by decide : 20 ≤ 170)).trans qLarge
  have rCast : (r : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast rUpper
  exact ⟨r, prime, rLarge, enoughLetters, enough_table_slots qMid qCubed rUpper,
    rCast.trans (mul_le_mul_of_nonneg_left (cast_le_cuberoot qCubed) (by norm_num))⟩

set_option exponentiation.threshold 1024 in
/-- The second prime used in §§4.2–4.3, including all numerical
hypotheses of the actual polynomial template-table theorem. -/
theorem exists_template_table_prime {p : ℕ} (large : (2 : ℕ) ^ 512 < p) :
    ∃ r : ℕ, r.Prime ∧ (2 : ℕ) ^ 170 ≤ r ∧ p ≤ r ^ 3 ∧
      95 * r ≤ p / (2 ^ 30) ∧ (r : ℝ) ≤ 4 * (p : ℝ) ^ (1 / 3 : ℝ) := by
  let q := Nat.nthRoot 3 p
  have threeNe : (3 : ℕ) ≠ 0 := by decide
  have qLarge : (2 : ℕ) ^ 170 ≤ q := by
    apply (Nat.le_nthRoot_iff threeNe).mpr
    calc
      ((2 : ℕ) ^ 170) ^ (3 : ℕ) = (2 : ℕ) ^ (170 * 3) := (pow_mul (2 : ℕ) 170 3).symm
      _ ≤ (2 : ℕ) ^ 512 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 170 * 3 ≤ 512)
      _ ≤ p := large.le
  exact exists_template_table_prime_from_floor qLarge (Nat.pow_nthRoot_le (Or.inl threeNe))
    (Nat.lt_pow_nthRoot_add_one threeNe _)

#print axioms exists_template_table_prime

end KiwiLean.R209
