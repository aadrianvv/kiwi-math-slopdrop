import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R209 §5: choice and size of the recursive prime

For a large alphabet size \(k\), choose the prime from Bertrand's
theorem at the integer cube root of \(k/16\). The two successive
cube bounds account for the tag alphabet and the contraction (5).
The recursive label alphabet is strictly smaller than \(k\).
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- The prime-dependent numerical input (5) needs only the upper
cube comparison. Using \(16p^3 \le (3p)^3\) keeps the rational
exponent arithmetic explicit. -/
theorem reciprocal_square_le_recursion_scale {p k : ℕ}
    (pPositive : 0 < p) (kPositive : 0 < k) (cubeUpper : k ≤ 16 * p ^ 3) :
    1 / (p : ℝ) ^ (2 : ℕ) ≤ 32 * (k : ℝ) ^ (-2 / 3 : ℝ) := by
  let P := (p : ℝ)
  let K := (k : ℝ)
  have pR : 0 < P := Nat.cast_pos.mpr pPositive
  have kR : 0 < K := Nat.cast_pos.mpr kPositive
  have cubeR : K ≤ 16 * P ^ (3 : ℕ) := by
    change (k : ℝ) ≤ 16 * (p : ℝ) ^ (3 : ℕ)
    exact_mod_cast cubeUpper
  have coarse : K ≤ (3 * P) ^ (3 : ℕ) := cubeR.trans (by
    calc
      _ ≤ 27 * P ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg pR.le _)
      _ = _ := by ring)
  have powerCap : K ^ (2 / 3 : ℝ) ≤ 9 * P ^ (2 : ℕ) := by
    calc
      _ ≤ ((3 * P) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow kR.le coarse (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 3 * P) 3]
        have expEq : (↑(3 : ℕ) : ℝ) * (2 / 3) = (↑(2 : ℕ) : ℝ) := by norm_num
        rw [expEq, Real.rpow_natCast]
        ring
  have posQ : 0 < K ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos kR _
  calc
    _ ≤ 32 / K ^ (2 / 3 : ℝ) :=
      (div_le_div_iff₀ (sq_pos_of_pos pR) posQ).mpr
        (by nlinarith only [powerCap, sq_nonneg P])
    _ = _ := by
      change _ = 32 * K ^ (-2 / 3 : ℝ)
      rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by ring, Real.rpow_neg kR.le, div_eq_mul_inv]

set_option exponentiation.threshold 2048 in
/-- Exact finite parameters from (5) and the subsequent strict size
decrease, with the prime in the stated open Bertrand interval. -/
theorem exists_recursive_prime_parameters {k : ℕ} (large : (2 : ℕ) ^ 1600 < k) :
    ∃ p : ℕ, p.Prime ∧
      Nat.nthRoot 3 (k / 16) < p ∧ p < 2 * Nat.nthRoot 3 (k / 16) ∧
      (2 : ℕ) ^ 512 < p ∧ 2 * p ^ 3 ≤ k ∧ k < 16 * p ^ 3 ∧
      1 / (p : ℝ) ^ (2 : ℕ) ≤ 32 * (k : ℝ) ^ (-2 / 3 : ℝ) ∧
      (2 : ℕ) ^ 30 * p ^ 2 < k := by
  let root := Nat.nthRoot 3 (k / 16)
  have threeNe : (3 : ℕ) ≠ 0 := by decide
  have sixteenPos : 0 < (16 : ℕ) := by decide
  have rootLarge : (2 : ℕ) ^ 512 ≤ root := by
    apply (Nat.le_nthRoot_iff threeNe).mpr
    apply (Nat.le_div_iff_mul_le sixteenPos).mpr
    calc
      ((2 : ℕ) ^ 512) ^ (3 : ℕ) * 16 = (2 : ℕ) ^ 1540 := by
        rw [← pow_mul, show (16 : ℕ) = 2 ^ (4 : ℕ) by decide, ← pow_add]
      _ ≤ (2 : ℕ) ^ 1600 := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by decide)
      _ ≤ k := large.le
  have rootPositive : 0 < root := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le rootLarge
  obtain ⟨p, prime, rootLt, pLe⟩ := Nat.exists_prime_lt_and_le_two_mul root rootPositive.ne'
  have pLarge : (2 : ℕ) ^ 512 < p := rootLarge.trans_lt rootLt
  have twoLtP : 2 < p :=
    (show 2 ≤ (2 : ℕ) ^ 512 from Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by decide : 1 ≤ 512)).trans_lt pLarge
  have pLt : p < 2 * root := lt_of_le_of_ne pLe (fun eq =>
    twoLtP.ne' ((prime.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp ⟨root, eq⟩))
  have floorLower : root ^ 3 ≤ k / 16 := Nat.pow_nthRoot_le (Or.inl threeNe)
  have rootAlphabet : 16 * root ^ 3 ≤ k := by
    have lower := (Nat.le_div_iff_mul_le sixteenPos).mp floorLower
    simpa only [Nat.mul_comm (root ^ 3) 16] using lower
  have alphabet : 2 * p ^ 3 ≤ k := by
    calc
      _ ≤ 2 * (2 * root) ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left pLe 3)
      _ = 16 * root ^ 3 := by ring
      _ ≤ k := rootAlphabet
  have floorUpper : k / 16 < (root + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one threeNe _
  have cubeUpper : k < 16 * p ^ 3 := by
    have next := (Nat.div_lt_iff_lt_mul sixteenPos).mp floorUpper
    calc
      _ < 16 * (root + 1) ^ 3 := by simpa only [Nat.mul_comm ((root + 1) ^ 3) 16] using next
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_of_lt rootLt) 3)
  have kPositive : 0 < k := Nat.zero_lt_of_lt large
  have tLtP : (2 : ℕ) ^ 30 < p :=
    (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by decide : 30 ≤ 512)).trans_lt pLarge
  have decrease : (2 : ℕ) ^ 30 * p ^ 2 < k := by
    calc
      _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right tLtP (pow_pos prime.pos _)
      _ = p ^ 3 := by ring
      _ ≤ 2 * p ^ 3 := by omega
      _ ≤ k := alphabet
  exact ⟨p, prime, rootLt, pLt, pLarge, alphabet, cubeUpper,
    reciprocal_square_le_recursion_scale prime.pos kPositive cubeUpper.le, decrease⟩

#print axioms reciprocal_square_le_recursion_scale
#print axioms exists_recursive_prime_parameters

end KiwiLean.R209
