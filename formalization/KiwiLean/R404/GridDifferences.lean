module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! R404 §5: forward differences at fixed parameter and the exact
summation-by-parts step on the volume grid. -/

open Finset

namespace KiwiLean.R404

def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, q, k => q k
  | j + 1, q, k => diff j q (k+1) - diff j q k

def scaled (M C : ℝ) (j : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  C * M ^ (j+1) * diff j q k

theorem scaled_sub_eq {M C : ℝ} (hM : M ≠ 0) (j k : ℕ) (q : ℕ → ℝ) :
    scaled M C j q (k+1) - scaled M C j q k = scaled M C (j+1) q k / M := by
  unfold scaled
  rw [diff, pow_succ M (j+1)]
  field_simp [hM]

private theorem telescope_shift (f : ℕ → ℝ) (m L : ℕ) :
    (∑ i ∈ range L, (f (m+i+1) - f (m+i))) = f (m+L) - f m := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.add_assoc]
    ring

theorem scaled_telescope {M C : ℝ} (hM : M ≠ 0) (j m L : ℕ) (q : ℕ → ℝ) :
    scaled M C j q (m+L) - scaled M C j q m =
      (∑ i ∈ range L, scaled M C (j+1) q (m+i)) / M := by
  rw [← telescope_shift (scaled M C j q) m L]
  simp_rw [scaled_sub_eq hM]
  simp only [div_eq_mul_inv, sum_mul]

/-- A uniform bound on the next scaled difference is a uniform grid
Lipschitz bound on every interval over which the hypothesis holds. -/
theorem scaled_grid_lipschitz {M C B : ℝ} (hM : 0 < M) (j m L : ℕ) (q : ℕ → ℝ)
    (bound : ∀ i ∈ range L, |scaled M C (j+1) q (m+i)| ≤ B) :
    |scaled M C j q (m+L) - scaled M C j q m| ≤ B * (L : ℝ) / M := by
  rw [scaled_telescope hM.ne', abs_div, abs_of_pos hM]
  apply div_le_div_of_nonneg_right _ hM.le
  calc
    _ ≤ ∑ i ∈ range L, |scaled M C (j+1) q (m+i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ range L, B := sum_le_sum bound
    _ = _ := by simp [mul_comm]

#print axioms scaled_telescope
#print axioms scaled_grid_lipschitz

end KiwiLean.R404
