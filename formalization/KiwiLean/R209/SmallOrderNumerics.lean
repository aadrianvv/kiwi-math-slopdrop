import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R209: exact numerical budget for the small-order family

For h = ceil(4 sqrt(r)), the forbidden-subsequence union bound fits
strictly below one when r ≥ 2^170. This file proves the exact factorial
comparison using the elementary exponential-series bound and keeps it
separate from the finite counting argument.
-/

namespace KiwiLean.R209

/-- The exact forbidden common-subsequence length from §4.2. -/
noncomputable def smallOrderWitnessLength (r : ℕ) : ℕ := ⌈4 * Real.sqrt (r : ℝ)⌉₊

private theorem exp_two_over_sixteen_le_half_decay :
    Real.exp (1 : ℝ) ^ 2 / 16 ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have expFive : Real.exp (5 : ℝ) < (3 : ℝ) ^ 5 := by
    calc
      Real.exp (5 : ℝ) = Real.exp (1 : ℝ) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < _ := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
  have expSquare : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp (5 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have small : Real.exp (5 / 2 : ℝ) < 16 := by
    have nonneg := Real.exp_nonneg (5 / 2 : ℝ)
    nlinarith [expFive, expSquare]
  have productSmall : Real.exp (1 : ℝ) ^ 2 * Real.exp (1 / 2 : ℝ) < 16 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    convert small using 1
    norm_num
  calc
    Real.exp (1 : ℝ) ^ 2 / 16 ≤ (16 / Real.exp (1 / 2 : ℝ)) / 16 :=
      div_le_div_of_nonneg_right ((le_div_iff₀ (Real.exp_pos _)).2 productSmall.le) (by norm_num)
    _ = Real.exp (-(1 / 2 : ℝ)) := by rw [Real.exp_neg]; field_simp

/-- The expected number of length-h agreements with one fixed order is at
most exp(-h/2), provided h²≥16r. -/
theorem small_order_choose_ratio_le_decay {r h : ℕ} (hpos : 0 < h)
    (threshold : 16 * (r : ℝ) ≤ (h : ℝ) ^ 2) :
    (r.choose h : ℝ) / (h.factorial : ℝ) ≤ Real.exp (-(h : ℝ) / 2) := by
  have factPos : (0 : ℝ) < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
  have realH : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hpos
  have expPos : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
  have lower : ((h : ℝ) / Real.exp (1 : ℝ)) ^ h ≤ (h.factorial : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul, div_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_one, mul_comm] using
      (div_le_iff₀ factPos).1 (Real.pow_div_factorial_le_exp (h : ℝ) realH.le h)
  have baseBound : (r : ℝ) / ((h : ℝ) / Real.exp (1 : ℝ)) ^ 2 ≤ Real.exp (1 : ℝ) ^ 2 / 16 := by
    calc
      (r : ℝ) / ((h : ℝ) / Real.exp (1 : ℝ)) ^ 2 =
          (r : ℝ) * Real.exp (1 : ℝ) ^ 2 / (h : ℝ) ^ 2 := by field_simp
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by
        calc
          (r : ℝ) * Real.exp (1 : ℝ) ^ 2 * 16 = Real.exp (1 : ℝ) ^ 2 * (16 * (r : ℝ)) := by ring
          _ ≤ Real.exp (1 : ℝ) ^ 2 * (h : ℝ) ^ 2 := mul_le_mul_of_nonneg_left threshold (sq_nonneg _))
  calc
    (r.choose h : ℝ) / (h.factorial : ℝ) ≤ (((r : ℝ) ^ h) / (h.factorial : ℝ)) / (h.factorial : ℝ) :=
      div_le_div_of_nonneg_right (Nat.choose_le_pow_div h r) factPos.le
    _ = (r : ℝ) ^ h / (h.factorial : ℝ) ^ 2 := by rw [div_div, pow_two]
    _ ≤ (r : ℝ) ^ h / (((h : ℝ) / Real.exp (1 : ℝ)) ^ h) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) lower 2)
    _ = ((r : ℝ) / ((h : ℝ) / Real.exp (1 : ℝ)) ^ 2) ^ h := by
      rw [div_pow (r : ℝ) (((h : ℝ) / Real.exp (1 : ℝ)) ^ 2) h,
        ← pow_mul ((h : ℝ) / Real.exp (1 : ℝ)) h 2,
        ← pow_mul ((h : ℝ) / Real.exp (1 : ℝ)) 2 h, Nat.mul_comm h 2]
    _ ≤ (Real.exp (1 : ℝ) ^ 2 / 16) ^ h := pow_le_pow_left₀ (by positivity) baseBound _
    _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ h :=
      pow_le_pow_left₀ (by positivity) exp_two_over_sixteen_le_half_decay _
    _ = Real.exp (-(h : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- At the stated field sizes the chosen threshold fits in the alphabet,
and the exact factorial/count criterion holds for r^96 orders. -/
theorem small_order_factorial_budget {r : ℕ} (large : 2 ^ 170 ≤ r) :
    smallOrderWitnessLength r ≤ r ∧
      r ^ 96 * r.choose (smallOrderWitnessLength r) < (smallOrderWitnessLength r).factorial := by
  have rPositive : 0 < r := (by decide : 0 < 2 ^ 170).trans_le large
  have realR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast rPositive
  let x := Real.sqrt (r : ℝ)
  let y := Real.sqrt x
  let h := smallOrderWitnessLength r
  have xNonneg : 0 ≤ x := Real.sqrt_nonneg _
  have yNonneg : 0 ≤ y := Real.sqrt_nonneg _
  have xSq : x ^ 2 = (r : ℝ) := Real.sq_sqrt realR.le
  have ySq : y ^ 2 = x := Real.sq_sqrt xNonneg
  have yFourth : y ^ 4 = (r : ℝ) := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ySq, xSq]
  have lowerY : 384 ≤ y := by
    have enormous : (384 : ℝ) ^ 4 ≤ (r : ℝ) := by
      exact_mod_cast (by decide : (384 : ℕ) ^ 4 ≤ 2 ^ 170).trans large
    by_contra! contrary
    have small := pow_lt_pow_left₀ contrary yNonneg (n := 4) (by decide)
    exact small.not_ge (yFourth.symm ▸ enormous)
  have lowerX : 4 ≤ x :=
    (by norm_num : (4 : ℝ) ≤ 384 ^ 2).trans
      ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 384) lowerY 2).trans_eq ySq)
  have enoughH : 4 * x ≤ (h : ℝ) := Nat.le_ceil _
  have within : h ≤ r := Nat.ceil_le.2 (by nlinarith [mul_nonneg (sub_nonneg.2 lowerX) xNonneg])
  have realH : (0 : ℝ) < (h : ℝ) := by linarith
  have hpos : 0 < h := by exact_mod_cast realH
  have threshold : 16 * (r : ℝ) ≤ (h : ℝ) ^ 2 := by
    calc
      16 * (r : ℝ) = (4 * x) ^ 2 := by rw [mul_pow, xSq]; norm_num
      _ ≤ (h : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) enoughH _
  have logBudget : (96 : ℝ) * Real.log (r : ℝ) < x := by
    have positiveY : 0 < y := (by norm_num : (0 : ℝ) < 384).trans_le lowerY
    have logY := Real.log_le_sub_one_of_pos positiveY
    have slack : 384 * (y - 1) < y ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 lowerY) yNonneg]
    rw [← yFourth, Real.log_pow]
    push_cast
    nlinarith [logY, slack, ySq]
  have expBudget : (r : ℝ) ^ 96 * Real.exp (-(h : ℝ) / 2) < 1 := by
    calc
      (r : ℝ) ^ 96 * Real.exp (-(h : ℝ) / 2) =
          Real.exp ((96 : ℝ) * Real.log (r : ℝ) + -(h : ℝ) / 2) := by
        have power := Real.exp_nat_mul (Real.log (r : ℝ)) 96
        rw [Real.exp_log realR] at power
        have power' : Real.exp ((96 : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ 96 := by
          simpa only [Nat.cast_ofNat] using power
        rw [Real.exp_add, power']
      _ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ratio : (r : ℝ) ^ 96 * ((r.choose h : ℝ) / (h.factorial : ℝ)) < 1 :=
    (mul_le_mul_of_nonneg_left (small_order_choose_ratio_le_decay hpos threshold) (by positivity)).trans_lt
      expBudget
  have count : (r : ℝ) ^ 96 * (r.choose h : ℝ) < (h.factorial : ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (h.factorial : ℝ)), one_mul] at ratio
    exact ratio
  exact ⟨within, by exact_mod_cast count⟩

/-- Dropping the ceiling from a strict natural cutoff gives the squared
low-LCS premise used by the next section. -/
theorem squared_le_sixteen_mul_of_lt_witnessLength {r l : ℕ} (short : l < smallOrderWitnessLength r) :
    l ^ 2 ≤ 16 * r := by
  have strict : (l : ℝ) < 4 * Real.sqrt (r : ℝ) := Nat.lt_ceil.1 short
  have square : (l : ℝ) ^ 2 ≤ 16 * (r : ℝ) := by
    calc
      (l : ℝ) ^ 2 ≤ (4 * Real.sqrt (r : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) strict.le 2
      _ = 16 * (r : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  exact_mod_cast square

end KiwiLean.R209
