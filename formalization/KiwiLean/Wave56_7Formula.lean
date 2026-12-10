module

public import KiwiLean.Wave56_7FiniteCore
public import KiwiLean.Wave56_7West
public import KiwiLean.Wave56_7EulerWords
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Push
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! Alignment of the finite coefficient vectors with the published formula. -/

@[expose] public section
namespace KiwiLean.Wave56_7
open Polynomial

noncomputable def zhangExpression (E : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  C 6 * E n - C 26 * X * E (n-2) -
    C (15*(n:ℝ)-30)*X*(X+1)*E (n-3) -
    (C (3*(n:ℝ)^2-12*n+10)*(X^3+X) + C (12*(n:ℝ)^2-48*n+28)*X^2)*E (n-4)

private theorem shiftCoeff (n s i : ℕ) :
    ((X:ℝ[X])^s * eulerianPoly n).coeff i = (getEuler (eulerianCoeffs n) s i : ℝ) := by
  rw [coeff_X_pow_mul']
  by_cases h : s ≤ i <;> simp [getEuler,h,coeff_eulerianPoly]

private theorem zhangCoeff (n i : ℕ) :
    (zhangExpression eulerianPoly n).coeff i =
      (west6Entry n (eulerianCoeffs n) (eulerianCoeffs (n-2))
        (eulerianCoeffs (n-3)) (eulerianCoeffs (n-4)) i : ℝ) := by
  let Z (s a : ℕ) : ℝ[X] := X^s * eulerianPoly a
  have hZ (s a : ℕ) : (Z s a).coeff i = (getEuler (eulerianCoeffs a) s i : ℝ) := shiftCoeff ..
  have hex : zhangExpression eulerianPoly n =
      C 6*Z 0 n - C 26*Z 1 (n-2) -
      C (15*(n:ℝ)-30)*Z 1 (n-3) - C (15*(n:ℝ)-30)*Z 2 (n-3) -
      C (3*(n:ℝ)^2-12*n+10)*Z 1 (n-4) -
      C (12*(n:ℝ)^2-48*n+28)*Z 2 (n-4) -
      C (3*(n:ℝ)^2-12*n+10)*Z 3 (n-4) := by unfold zhangExpression Z; ring
  rw [hex]
  simp only [coeff_sub, coeff_C_mul, hZ, west6Entry, Int.cast_sub, Int.cast_mul,
    Int.cast_add, Int.cast_ofNat, Int.cast_natCast, Int.cast_pow]

theorem west6Poly_eq_zhang {n : ℕ} (hn : 6 ≤ n) :
    west6Poly n = zhangExpression eulerianPoly n := by
  ext i
  rw [coeff_west6Poly, zhangCoeff]
  by_cases hi : i < n
  · simp [west6Coeffs,show n ≠ 4 by omega, show n ≠ 5 by omega,hi]
  · rw [List.getD_eq_default _ _ (by rw [west6Coeffs_length hn]; omega)]
    have hz (s t : ℕ) (hs : s ≤ t) (ht : t ≤ 4) :
        getEuler (eulerianCoeffs (n-t)) s i = 0 := by
      rw [getEuler, ite_eq_left (by omega), List.getD_eq_default _ _ (by rw [eulerianCoeffs_length]; omega)]
      rfl
    simp only [west6Entry]
    simp only [show getEuler (eulerianCoeffs n) 0 i = 0 by simpa using hz 0 0 (by decide) (by decide),
      hz 1 2 (by decide) (by decide),hz 1 3 (by decide) (by decide),hz 2 3 (by decide) (by decide),
      hz 1 4 (by decide) (by decide),hz 2 4 (by decide) (by decide),hz 3 4 (by decide) (by decide),
      mul_zero,sub_zero]

/-- The combinatorial formula and the identification of the Eulerian family
suffice to transfer the finite certificates to West's sorting operator. -/
theorem west6Poly_eq_six_west (formula : ZhangKitaevFormula)
    {n : ℕ} (hn : 6 ≤ n) :
    west6Poly n = C 6 * westDescentPoly n (n-4) := by
  rw [west6Poly_eq_zhang hn, formula n hn]
  simp only [zhangExpression, eulerianDescentPoly_eq_eulerianPoly]

#print axioms west6Poly_eq_six_west
end KiwiLean.Wave56_7
