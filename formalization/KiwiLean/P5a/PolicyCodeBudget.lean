module

public import KiwiLean.P5a.PolicyCodeSigned

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Description lengths at sparse and dense resolutions

For a tree with at most a constant times `Np(1+log(1/p))` nodes, a bound
on the sum of the two-thirds powers of the density differences gives
the sparse description bound (8). At resolution ratio `q = R/r`, a
first moment estimate for signed errors gives the dense bound (9).
-/

@[expose] public section
namespace KiwiLean.P5a.PolicyCode

open Real

variable {N C p A q : ℝ}

/-- An explicit version of the sparse bound for a list of rounded
density differences. Here `A` is the coding factor and `p` is the
fraction of parents retained in the list. -/
theorem sparse_length (l : List ℤ) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hA : 1 ≤ A)
    (hlo : N * p ≤ l.length) (hhi : (l.length : ℝ) ≤ C * N * p * (1 + log (1 / p)))
    (hsum : (l.map fun x : ℤ => (x.natAbs : ℝ) ^ (2 / 3 : ℝ)).sum ≤
      C * (l.length + N * A ^ (1 / 3 : ℝ))) :
    ((encodeSigned l).length : ℝ) ≤ 7 * C * (1 + log (1 + 2 * C)) *
      N * p * (1 + log (1 / p)) ^ 2 * (1 + log A) := by
  have ha := zero_lt_one.trans_le hA
  have hpi : 1 ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith only [hp₁])
  have hprod : 1 ≤ A * (1 / p) := one_le_mul_of_one_le_of_one_le hA hpi
  have hratio : A ^ (1 / 3 : ℝ) ≤ A := by
    have h := Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hu : N * A ^ (1 / 3 : ℝ) ≤ l.length * (A * (1 / p)) := by
    calc
      _ ≤ N * A := mul_le_mul_of_nonneg_left hratio hN
      _ = N * p * (A * (1 / p)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)
  have hs := encodeSigned_length_of_two_thirds l
    (show 0 ≤ 2 * C * (A * (1 / p)) by positivity)
    (hsum.trans (by
      have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) l.length) hprod
      linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ hu) hC]))
  have hlog := log_le_log (by positivity) (show 1 + 2 * C * (A * (1 / p)) ≤
      (1 + 2 * C) * (A * (1 / p)) by linarith only [hprod])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' (by positivity)] at hlog
  have h₁ := log_nonneg hA
  have h₂ := log_nonneg hpi
  have h₃ := log_nonneg (by linarith : 1 ≤ 1 + 2 * C)
  have hb : 1 + log (1 + 2 * C * (A * (1 / p))) ≤
      (1 + log (1 + 2 * C)) * (1 + log (1 / p)) * (1 + log A) := by
    linarith only [hlog, mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃,
      mul_nonneg (mul_nonneg h₁ h₂) h₃]
  apply hs.trans
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi
    (by norm_num : (0 : ℝ) ≤ 7)) (by positivity))
  exact le_of_eq (by ring)

/-- First-moment budget at a dense precision. One list may contain both
skipped counts and signed errors in the predicted retained counts. -/
theorem dense_length (l : List ℤ) (hC : 0 ≤ C) (hA : 1 ≤ A) (hq : 1 ≤ q)
    (hhi : (l.length : ℝ) ≤ C * N)
    (hsum : ((l.map Int.natAbs).sum : ℝ) ≤ C * l.length * (A + q)) :
    ((encodeSigned l).length : ℝ) ≤
      5 * C * (1 + log (1 + 2 * C)) * N * (1 + log A + log q) := by
  have ha := zero_lt_one.trans_le hA
  have hq' := zero_lt_one.trans_le hq
  have hs := encodeSigned_length_of_sum_le l (show 0 ≤ C * (A + q) by positivity)
    (hsum.trans_eq (by ring))
  have hprod := one_le_mul_of_one_le_of_one_le hA hq
  have hAq : A + q ≤ 2 * (A * q) := by
    linarith only [le_mul_of_one_le_right ha.le hq, le_mul_of_one_le_left hq'.le hA]
  have hlog := log_le_log (by positivity) (show 1 + C * (A + q) ≤
      (1 + 2 * C) * (A * q) by
        linarith only [hprod, mul_le_mul_of_nonneg_left hAq hC])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' hq'.ne'] at hlog
  have h₁ := log_nonneg hA
  have h₂ := log_nonneg hq
  have h₃ := log_nonneg (by linarith : 1 ≤ 1 + 2 * C)
  have hb : 1 + log (1 + C * (A + q)) ≤
      (1 + log (1 + 2 * C)) * (1 + log A + log q) := by
    linarith only [hlog, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃]
  apply hs.trans
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi
    (by norm_num : (0 : ℝ) ≤ 5)) (by positivity))
  exact le_of_eq (by ring)

end KiwiLean.P5a.PolicyCode
