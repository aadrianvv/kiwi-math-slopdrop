module

public import KiwiLean.Wave56_7FiniteCore
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! Matching the coefficient-list Eulerian recurrence to its ordinary differential recurrence. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial

/-- The ordinary Eulerian step when the current polynomial is indexed by its degree. -/
noncomputable def ordinaryStep (k : ℕ) (P : ℝ[X]) : ℝ[X] :=
  (1 + C ((k : ℝ)+1)*X)*P + X*(1-X)*P.derivative

/-- The ordinary Eulerian family, starting with one-letter permutations at index zero. -/
noncomputable def eulerOrd : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => ordinaryStep k (eulerOrd k)

private theorem ordinaryStep_expand (k : ℕ) (P : ℝ[X]) :
    ordinaryStep k P = P + C ((k : ℝ)+1)*(X*P) + X*P.derivative - X*(X*P.derivative) := by
  unfold ordinaryStep
  ring

private theorem coeff_ordinaryStep_zero (k : ℕ) (P : ℝ[X]) :
    (ordinaryStep k P).coeff 0 = P.coeff 0 := by
  simp only [ordinaryStep_expand, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero,
    mul_zero, add_zero, sub_zero]

private theorem coeff_ordinaryStep_succ (k i : ℕ) (P : ℝ[X]) :
    (ordinaryStep k P).coeff (i+1) =
      ((i : ℝ)+2)*P.coeff (i+1) + ((k : ℝ)+1-i)*P.coeff i := by
  simp only [ordinaryStep_expand, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul,
    coeff_derivative]
  cases i with
  | zero =>
    simp only [coeff_X_mul_zero, Nat.cast_zero, zero_add, sub_zero]
    ring
  | succ i =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

private theorem eulerianPoly_step (k : ℕ) :
    eulerianPoly (k+2) = ordinaryStep k (eulerianPoly (k+1)) := by
  apply Polynomial.ext
  intro i
  rw [coeff_eulerianPoly]
  by_cases hi : i < k+2
  · rw [eulerianCoeffs_step hi]
    cases i with
    | zero =>
      simp [coeff_ordinaryStep_zero, coeff_eulerianPoly]
    | succ i =>
      rw [coeff_ordinaryStep_succ, coeff_eulerianPoly, coeff_eulerianPoly]
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul]
      rw [Nat.cast_sub (by omega : i+1 ≤ k+2)]
      push_cast
      ring
  · have hlen (j : ℕ) (hj : k+1 ≤ j) : (eulerianCoeffs (k+1)).getD j 0 = 0 :=
      List.getD_eq_default _ _ (by rw [eulerianCoeffs_length]; omega)
    rw [List.getD_eq_default _ _ (by rw [eulerianCoeffs_length]; omega), Nat.cast_zero]
    cases i with
    | zero => omega
    | succ i =>
      rw [coeff_ordinaryStep_succ, coeff_eulerianPoly, coeff_eulerianPoly,
        hlen (i+1) (by omega), hlen i (by omega)]
      simp

/-- The finite coefficient table and the ordinary differential recurrence give the
same Eulerian polynomial for every positive number of letters. -/
theorem eulerianPoly_eq_eulerOrd {n : ℕ} (hn : 0 < n) :
    eulerianPoly n = eulerOrd (n-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  clear hn
  induction k with
  | zero => simp [eulerianPoly, eulerianCoeffs, coeffListPoly, eulerOrd]
  | succ k ih => rw [eulerianPoly_step, eulerOrd, ih]

#print axioms eulerianPoly_eq_eulerOrd

end KiwiLean.Wave56_7
