import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R209 §5.2: numerical contraction of the interval bound

The number of recursive labels is \(M=tp^2\), and each of the blocks
has length \(L_0=bp\). In the middle term the powers of \(p\) combine
as \(p^{-4/3}p^{1/3}/p=p^{-2}\). The remaining \(t^{-2/3}\) is the
gain that makes the induction constant contract.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- The elementary floor estimate used for \(b=\lfloor p/t\rfloor\). -/
theorem twice_floor_mul_ge {p t : ℕ} (tPositive : 0 < t) (tLeP : t ≤ p) :
    p ≤ 2 * (p / t) * t := by
  have bPositive : 0 < p / t := Nat.div_pos tLeP tPositive
  have blockPays : t ≤ t * (p / t) := by
    simpa using Nat.mul_le_mul_left t bPositive
  have remainder := Nat.mod_lt p tPositive
  have split := Nat.mod_add_div p t
  rw [Nat.mul_assoc, Nat.mul_comm (p / t) t]
  omega

/-- First numerical inequality in (6), allowing a table comparison
bound smaller than \(8192bp^{1/3}\). -/
theorem interval_rate_le_split {p b t C scoreCap : ℝ}
    (pPositive : 0 < p) (bPositive : 0 < b) (tPositive : 0 < t)
    (cNonnegative : 0 ≤ C) (floorBound : p ≤ 2 * b * t)
    (scoreBound : scoreCap ≤ 8192 * b * p ^ (1 / 3 : ℝ)) :
    (3 / (b * p)) * (4 + C * (t * p ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) * scoreCap +
      6 * (b * p) / p ^ (2 : ℕ)) ≤
      (24 * t + 24576 * C * t ^ (-2 / 3 : ℝ) + 18) / p ^ (2 : ℕ) := by
  have sqPositive : 0 < p ^ (2 : ℕ) := sq_pos_of_pos pPositive
  have ordinary : 3 / (b * p) * 4 ≤ 24 * t / p ^ (2 : ℕ) := by
    calc
      3 / (b * p) * 4 = (12 * p / b) / p ^ (2 : ℕ) := by
        field_simp [pPositive.ne', bPositive.ne']
        ring
      _ ≤ 24 * t / p ^ (2 : ℕ) := by
        apply (div_le_div_iff_of_pos_right sqPositive).mpr
        apply (div_le_iff₀ bPositive).mpr
        nlinarith only [floorBound]
  have powerProduct :
      (p ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) * p ^ (1 / 3 : ℝ) = 1 / p := by
    rw [← Real.rpow_natCast_mul pPositive.le 2, ← Real.rpow_add pPositive]
    have expEq : (↑(2 : ℕ) : ℝ) * (-2 / 3) + 1 / 3 = -1 := by norm_num
    rw [expEq, Real.rpow_neg_one, one_div]
  have recursive :
      3 / (b * p) * (C * (t * p ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) * scoreCap) ≤
        24576 * C * t ^ (-2 / 3 : ℝ) / p ^ (2 : ℕ) := by
    calc
      _ ≤ 3 / (b * p) * (C * (t * p ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) *
          (8192 * b * p ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left scoreBound (mul_nonneg cNonnegative (Real.rpow_nonneg (by positivity) _)))
          (by positivity)
      _ = _ := by
        rw [Real.mul_rpow tPositive.le (sq_nonneg p)]
        calc
          _ = (24576 * C * t ^ (-2 / 3 : ℝ)) * (b * ((p ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) *
                p ^ (1 / 3 : ℝ))) / (b * p) := by ring
          _ = _ := by
            rw [powerProduct]
            field_simp [pPositive.ne', bPositive.ne']
  have exceptional :
      3 / (b * p) * (6 * (b * p) / p ^ (2 : ℕ)) = 18 / p ^ (2 : ℕ) := by
    field_simp [pPositive.ne', bPositive.ne']
    ring
  rw [mul_add, mul_add, exceptional, add_div, add_div]
  exact add_le_add (add_le_add ordinary recursive) le_rfl

/-- The specific \(t=2^{30}\) makes the coefficient of the recursive
part exactly \(3/4\) after the factor thirty-two from (5). -/
theorem manuscript_split_ratio :
    32 * 24576 * ((2 : ℝ) ^ (30 : ℕ)) ^ (-2 / 3 : ℝ) = 3 / 4 := by
  rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)) 30]
  have expEq : (↑(30 : ℕ) : ℝ) * (-2 / 3) = -(↑(20 : ℕ) : ℝ) := by norm_num
  rw [expEq, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  norm_num

private theorem closed_interval_coefficient {t C w : ℝ}
    (arithmetic : 32 * (24 * t + 18) ≤ C / 4) (contraction : 32 * 24576 * w = 3 / 4) :
    (24 * t + 24576 * C * w + 18) * 32 ≤ C := by
  calc
    _ = 32 * (24 * t + 18) + C * (32 * 24576 * w) := by ring
    _ = 32 * (24 * t + 18) + C * (3 / 4) := by rw [contraction]
    _ ≤ C / 4 + C * (3 / 4) := add_le_add arithmetic le_rfl
    _ = C := by ring

/-- Last lines of (6), using the manuscript's constants and keeping
the prime-size estimate (5) explicit. -/
theorem interval_rate_le_manuscript {p b k scoreCap : ℝ}
    (pPositive : 0 < p) (bPositive : 0 < b) (kNonnegative : 0 ≤ k)
    (floorBound : p ≤ 2 * b * (2 : ℝ) ^ (30 : ℕ))
    (scoreBound : scoreCap ≤ 8192 * b * p ^ (1 / 3 : ℝ))
    (primeScale : 1 / p ^ (2 : ℕ) ≤ 32 * k ^ (-2 / 3 : ℝ)) :
    (3 / (b * p)) * (4 + (2 : ℝ) ^ (1600 : ℕ) *
      (((2 : ℝ) ^ (30 : ℕ)) * p ^ (2 : ℕ)) ^ (-2 / 3 : ℝ) * scoreCap +
      6 * (b * p) / p ^ (2 : ℕ)) ≤
      (2 : ℝ) ^ (1600 : ℕ) * k ^ (-2 / 3 : ℝ) := by
  let t := (2 : ℝ) ^ (30 : ℕ)
  let C := (2 : ℝ) ^ (1600 : ℕ)
  let w := t ^ (-2 / 3 : ℝ)
  have tPositive : 0 < t := by dsimp [t]; positivity
  have cNonnegative : 0 ≤ C := by dsimp [C]; positivity
  have wNonnegative : 0 ≤ w := Real.rpow_nonneg tPositive.le _
  have factorNonnegative : 0 ≤ 24 * t + 24576 * C * w + 18 := by positivity
  have arithmetic : 32 * (24 * t + 18) ≤ C / 4 := by
    have margin : 32 * (24 * t + 18) ≤ (2 : ℝ) ^ (42 : ℕ) / 4 := by dsimp [t]; norm_num
    have compare : (2 : ℝ) ^ (42 : ℕ) ≤ C :=
      pow_le_pow_right₀ (by norm_num) (by decide : 42 ≤ 1600)
    exact margin.trans (div_le_div_of_nonneg_right compare (by norm_num))
  have contraction : 32 * 24576 * w = 3 / 4 := manuscript_split_ratio
  have coefficient : (24 * t + 24576 * C * w + 18) * 32 ≤ C := by
    exact closed_interval_coefficient arithmetic contraction
  calc
    _ ≤ (24 * t + 24576 * C * w + 18) / p ^ (2 : ℕ) :=
      interval_rate_le_split pPositive bPositive tPositive cNonnegative floorBound scoreBound
    _ = (24 * t + 24576 * C * w + 18) * (1 / p ^ (2 : ℕ)) := by simp only [div_eq_mul_inv, one_mul]
    _ ≤ (24 * t + 24576 * C * w + 18) * (32 * k ^ (-2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left primeScale factorNonnegative
    _ = ((24 * t + 24576 * C * w + 18) * 32) * k ^ (-2 / 3 : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ C * k ^ (-2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right coefficient (Real.rpow_nonneg kNonnegative _)

#print axioms twice_floor_mul_ge
#print axioms interval_rate_le_split
#print axioms manuscript_split_ratio
#print axioms interval_rate_le_manuscript

end KiwiLean.R209
