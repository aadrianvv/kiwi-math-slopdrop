module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R402 §5: the fixed-surface Hilbert budget is impossible

The hypersurface Hilbert function is the difference of two four-variable
monomial counts. We prove its monotonicity globally and compute the exact
difference at k and k-b-2 with the manuscript's small-degree inequality.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceContradiction

/-- The degree-n Hilbert function of a degree-b nonzero hypersurface in four variables.
The second binomial is zero when n<b; no negative index is used. -/
def hypersurfaceHF (b n : ℕ) : ℕ := (n + 3).choose 3 - (n + 3 - b).choose 3

theorem hypersurfaceHF_mono (b : ℕ) : Monotone (hypersurfaceHF b) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold hypersurfaceHF
  by_cases hb : b ≤ n + 3
  · have next : (n + 1) + 3 - b = (n + 3 - b) + 1 := by omega
    have grow := Nat.choose_le_choose 2 (Nat.sub_le (n + 3) b)
    have fits := Nat.choose_le_choose 3 (Nat.sub_le (n + 3) b)
    rw [show (n + 1) + 3 = (n + 3) + 1 by omega,
      show (n + 3) + 1 - b = (n + 3 - b) + 1 by omega,
      Nat.choose_succ_succ' (n + 3) 2, Nat.choose_succ_succ' (n + 3 - b) 2]
    change _ ≤ (n + 3).choose 2 + (n + 3).choose 3 -
      ((n + 3 - b).choose 2 + (n + 3 - b).choose 3)
    omega
  · rw [show n + 3 - b = 0 by omega, show n + 1 + 3 - b = 0 by omega]
    exact Nat.choose_le_choose 3 (by omega)

private theorem six_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := calc
  _ = n.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
  _ = _ := by simp [Nat.descFactorial_succ, mul_comm, mul_assoc]

private theorem cast_six_choose_three (n : ℕ) (enough : 2 ≤ n) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  have h := congrArg Int.ofNat (six_choose_three n)
  change ((6 * n.choose 3 : ℕ) : ℤ) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) at h
  push_cast [Int.ofNat_sub (by omega : 1 ≤ n), Int.ofNat_sub enough] at h
  exact h

private theorem cast_six_hypersurfaceHF (b n : ℕ) (within : b ≤ n + 1) :
    (6 : ℤ) * (hypersurfaceHF b n : ℤ) =
      ((n : ℤ) + 3) * ((n : ℤ) + 2) * ((n : ℤ) + 1) -
      ((n : ℤ) + 3 - b) * ((n : ℤ) + 2 - b) * ((n : ℤ) + 1 - b) := by
  unfold hypersurfaceHF
  rw [Int.ofNat_sub (Nat.choose_le_choose 3 (Nat.sub_le (n + 3) b)), mul_sub,
    cast_six_choose_three (n + 3) (by omega), cast_six_choose_three (n + 3 - b) (by omega),
    Int.ofNat_sub (by omega : b ≤ n + 3)]
  push_cast
  ring

/-- The exact positive difference in §5, strengthened to an additive identity
which avoids truncated subtraction in the statement. -/
theorem hypersurfaceHF_gap_eq {b k : ℕ} (positive : 0 < b) (small : 4 * b < k + 2) :
    hypersurfaceHF b k = hypersurfaceHF b (k - b - 2) + b * (b + 2) * (k - b + 1) := by
  have main := cast_six_hypersurfaceHF b k (by omega)
  have tail := cast_six_hypersurfaceHF b (k - b - 2) (by omega)
  rw [Int.ofNat_sub (by omega : 2 ≤ k - b), Int.ofNat_sub (by omega : b ≤ k)] at tail
  norm_num at tail
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.ofNat_sub (by omega : b ≤ k)]
  nlinarith only [main, tail]

/-- The cubically exact margin is strict, including the case b=1. -/
theorem strict_hypersurfaceHF_gap {b k : ℕ} (positive : 0 < b) (small : 4 * b < k + 2) :
    2 * (b + 1).choose 3 < b * (b + 2) * (k - b + 1) := by
  have lhs := six_choose_three (b + 1)
  rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega] at lhs
  have strict : (b + 1) * b * (b - 1) < 3 * (b * (b + 2) * (k - b + 1)) := calc
    _ ≤ (b + 1) * b * b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < (b + 2) * b * b := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by omega) positive) positive
    _ ≤ _ := by
      rw [Nat.mul_comm (b + 2) b]
      have le_step : (b * (b + 2)) * b ≤ (b * (b + 2)) * (k - b + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  omega

/-- The actual §5 final numerical comparison. The left and right rank estimates are
the displayed two-cut/cokernel bound and the image-plus-colon-kernel bound respectively. -/
theorem contradiction_fixed_surface_budgets {b k l E : ℕ} (positive : 0 < b)
    (small : 4 * b < k + 2) (lowerIndex : l ≤ k - b - 2)
    (lower : hypersurfaceHF b k ≤ E + (b + 1).choose 3)
    (upper : E ≤ (b + 1).choose 3 + hypersurfaceHF b l) : False := by
  have mono := hypersurfaceHF_mono b lowerIndex
  have gap := hypersurfaceHF_gap_eq positive small
  have strict := strict_hypersurfaceHF_gap positive small
  omega

end KiwiLean.R402.FixedSurfaceContradiction
