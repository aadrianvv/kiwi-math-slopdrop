import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bergweiler–Eremenko §3: the decreasing-matrix slack

This is the first arithmetic lemma behind the historical word-length
bound. For a determinant-one matrix with descending absolute entries,
the reverse triangle inequality gives a nearly exact product relation.
Comparing the two integer gaps forces nonnegative slack. Vanishing
slack forces both gaps to be one and the trace magnitude to be two.
This file does not claim the subsequent block induction of Theorem 3.1.
-/

namespace KiwiLean.R400

/-- The order on the four absolute entries used in BE Lemma 3.1. -/
structure BEDecreasing (a b c d : ℤ) : Prop where
  bottomBelowRight : |d| < |b|
  rightBelowTop : |b| < |a|
  bottomBelowLeft : |d| < |c|
  leftBelowTop : |c| < |a|

def beDecreasingSlack (a b c d : ℤ) : ℤ := |a| - |b| - |c| + |d|

/-- The determinant-one part of BE Lemma 3.1, including its parabolic
boundary. The nonzero d condition holds in Γ(2) since d is odd. -/
theorem beDecreasingSlack_nonneg_and_zero_trace {a b c d : ℤ}
    (decreasing : BEDecreasing a b c d) (determinant : a * d - b * c = 1) (dNonzero : d ≠ 0) :
    0 ≤ beDecreasingSlack a b c d ∧
      (beDecreasingSlack a b c d = 0 → |a + d| = 2) := by
  let A := |a|
  let B := |b|
  let C := |c|
  let D := |d|
  let s := A - B
  let t := C - D
  have dPositive : 0 < D := abs_pos.mpr dNonzero
  have sPositive : 0 < s := sub_pos.mpr decreasing.rightBelowTop
  have tPositive : 0 < t := sub_pos.mpr decreasing.bottomBelowLeft
  have diagonalGap : D < B := decreasing.bottomBelowRight
  have determinantNear : |A * D - B * C| ≤ (1 : ℤ) := by
    dsimp [A, B, C, D]
    rw [← abs_mul, ← abs_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [determinant, abs_one])
  have gapProduct : |D * s - B * t| ≤ (1 : ℤ) := by
    have same : D * s - B * t = A * D - B * C := by dsimp [s, t]; ring
    simpa only [same] using determinantNear
  have gapsOrdered : t ≤ s := by
    by_contra! wrong
    have small : D * s ≤ D * (t - 1) :=
      mul_le_mul_of_nonneg_left (by omega) dPositive.le
    have strict : D * t < B * t := mul_lt_mul_of_pos_right diagonalGap tPositive
    have lower := (abs_le.mp gapProduct).1
    nlinarith
  have slackEq : beDecreasingSlack a b c d = s - t := by
    dsimp [beDecreasingSlack, s, t, A, B, C, D]; ring
  refine ⟨slackEq.symm ▸ sub_nonneg.mpr gapsOrdered, ?_⟩
  intro zero
  have gapsEqual : s = t := by omega
  have positiveGap : 0 < B - D := sub_pos.mpr diagonalGap
  have gapLeOne : (B - D) * s ≤ (1 : ℤ) := by
    have lower := (abs_le.mp gapProduct).1
    rw [← gapsEqual] at lower
    nlinarith
  have sOne : s = 1 := by
    have oneBelowGap : (1 : ℤ) ≤ B - D := by omega
    have lower := mul_le_mul_of_nonneg_right oneBelowGap sPositive.le
    omega
  have bDGap : B - D = 1 := by rw [sOne, mul_one] at gapLeOne; omega
  have aEq : A = B + 1 := by dsimp [s] at sOne; omega
  have cEq : C = B := by dsimp [t] at gapsEqual; omega
  have dEq : D = B - 1 := by omega
  have products : |a * d| - |b * c| = (-1 : ℤ) := by
    rw [abs_mul, abs_mul]
    change A * D - B * C = -1
    rw [aEq, cEq, dEq]
    ring
  have aNonzero : a ≠ 0 := by
    intro eq
    have aZero : A = 0 := by simp [A, eq]
    have : 0 ≤ B := abs_nonneg _
    omega
  have opposite : a * d < 0 := by
    by_contra! sameSign
    have diagPositive : 0 < a * d :=
      lt_of_le_of_ne sameSign (Ne.symm (mul_ne_zero aNonzero dNonzero))
    have offdiagNonnegative : 0 ≤ b * c := by omega
    rw [abs_of_pos diagPositive, abs_of_nonneg offdiagNonnegative, determinant] at products
    norm_num at products
  have absDiff : |a| - |d| = 2 := by change A - D = 2; omega
  rcases lt_or_gt_of_ne aNonzero with aNeg | aPos
  · have dPos : 0 < d := by
      by_contra! dNonpos
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos aNeg.le dNonpos)) opposite
    rw [abs_of_neg aNeg, abs_of_pos dPos] at absDiff
    rw [abs_of_nonpos (by omega : a + d ≤ 0)]
    omega
  · have dNeg : d < 0 := by
      by_contra! dNonneg
      exact (not_lt_of_ge (mul_nonneg aPos.le dNonneg)) opposite
    rw [abs_of_pos aPos, abs_of_neg dNeg] at absDiff
    rw [abs_of_nonneg (by omega : 0 ≤ a + d)]
    omega

private theorem intAbs_mod_two (x : ℤ) : |x| % 2 = x % 2 := by
  by_cases nonnegative : 0 ≤ x
  · rw [abs_of_nonneg nonnegative]
  · rw [abs_of_neg (lt_of_not_ge nonnegative)]
    omega

/-- For the odd diagonal/even off-diagonal data of Γ(2), any
nonparabolic decreasing matrix has the two units of slack required
in the BE length induction. -/
theorem beDecreasingSlack_two_of_nonparabolic {a b c d : ℤ}
    (decreasing : BEDecreasing a b c d) (determinant : a * d - b * c = 1)
    (oddA : a % 2 = 1) (evenB : b % 2 = 0) (evenC : c % 2 = 0) (oddD : d % 2 = 1)
    (nonparabolic : |a + d| ≠ 2) :
    2 ≤ beDecreasingSlack a b c d := by
  have dNonzero : d ≠ 0 := by omega
  obtain ⟨nonnegative, zeroCase⟩ :=
    beDecreasingSlack_nonneg_and_zero_trace decreasing determinant dNonzero
  have nonzero := nonparabolic ∘ zeroCase
  have even : beDecreasingSlack a b c d % 2 = 0 := by
    unfold beDecreasingSlack
    have pA := intAbs_mod_two a
    have pB := intAbs_mod_two b
    have pC := intAbs_mod_two c
    have pD := intAbs_mod_two d
    omega
  omega

end KiwiLean.R400
