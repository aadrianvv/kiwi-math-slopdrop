module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! Coefficient-list model of six times the retained descent polynomial. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial

/-- Eulerian coefficients in increasing degree, computed by insertion. -/
def eulerianCoeffs : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1]
  | n+2 =>
      let row := eulerianCoeffs (n+1)
      ((row ++ [0]).zip (0 :: row)).mapIdx fun i (xy : ℕ × ℕ) =>
        (i+1) * xy.1 + (n+2-i) * xy.2

theorem eulerianCoeffs_length (n : ℕ) : (eulerianCoeffs n).length = max n 1 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => simp [eulerianCoeffs, eulerianCoeffs_length (n+1)]

theorem eulerianCoeffs_step {n i : ℕ} (hi : i < n+2) :
    (eulerianCoeffs (n+2)).getD i 0 =
      (i+1) * (eulerianCoeffs (n+1)).getD i 0 +
        if i = 0 then 0 else (n+2-i) * (eulerianCoeffs (n+1)).getD (i-1) 0 := by
  let row := eulerianCoeffs (n+1)
  have hrow : row.length = n+1 := by simp [row, eulerianCoeffs_length]
  have hget : ∀ i < n+2, (row ++ [0]).getD i 0 = row.getD i 0 := by
    intro j hj
    by_cases hj' : j < row.length
    · rw [List.getD_eq_getElem _ _ (by simp [hrow]; omega),
        List.getElem_append_left hj', List.getD_eq_getElem _ _ hj']
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      have : j - row.length = 0 := by omega
      rw [this]
      exact (List.getD_eq_default _ _ (by omega)).symm
  have hlo : i < (row ++ [0]).length := by simp [hrow]; omega
  have hhi : i < (0 :: row).length := by simp [hrow]; omega
  change (((row ++ [0]).zip (0 :: row)).mapIdx (fun j (xy : ℕ × ℕ) =>
    (j+1) * xy.1 + (n+2-j) * xy.2)).getD i 0 = _
  rw [List.getD_eq_getElem _ _ (by simp [hrow]; omega), List.getElem_mapIdx, List.getElem_zip]
  change (i+1) * (row ++ [0])[i] + (n+2-i) * (0 :: row)[i] = _
  rw [← List.getD_eq_getElem _ 0 hlo, hget i hi, ← List.getD_eq_getElem _ 0 hhi]
  cases i <;> simp [row]

/-- A coefficient list in increasing order, interpreted over the reals. -/
noncomputable def coeffListPoly : List ℤ → Polynomial ℝ
  | [] => 0
  | c :: cs => C (c : ℝ) + X * coeffListPoly cs

theorem coeff_coeffListPoly (cs : List ℤ) (i : ℕ) :
    (coeffListPoly cs).coeff i = (cs.getD i 0 : ℝ) := by
  induction cs generalizing i with
  | nil => simp [coeffListPoly]
  | cons c cs ih =>
      cases i with
      | zero => simp [coeffListPoly]
      | succ i =>
          rw [coeffListPoly, coeff_add, coeff_X_mul, ih]
          have hh : (C (c : ℝ)).coeff (i+1) = 0 := coeff_C_succ
          rw [hh, zero_add]
          rfl

/-- Eulerian polynomial in the same normalization as the descent polynomial. -/
noncomputable def eulerianPoly (n : ℕ) : Polynomial ℝ :=
  coeffListPoly ((eulerianCoeffs n).map (↑))

theorem coeff_eulerianPoly (n i : ℕ) :
    (eulerianPoly n).coeff i = (eulerianCoeffs n).getD i 0 := by
  rw [eulerianPoly, coeff_coeffListPoly]
  simpa only [Int.ofNat_zero, Int.cast_natCast] using
    congrArg (fun z : ℤ => (z : ℝ))
      (List.getD_map (l := eulerianCoeffs n) (d := 0) (n := i) (fun t => (t : ℤ)))

def getEuler (row : List ℕ) (shift i : ℕ) : ℤ :=
  if shift ≤ i then row.getD (i-shift) 0 else 0

def west6Entry (n : ℕ) (u v w y : List ℕ) (i : ℕ) : ℤ :=
  6 * getEuler u 0 i
    - 26 * getEuler v 1 i
    - (15*(n : ℤ)-30) * getEuler w 1 i
    - (15*(n : ℤ)-30) * getEuler w 2 i
    - (3*(n : ℤ)^2-12*(n : ℤ)+10) * getEuler y 1 i
    - (12*(n : ℤ)^2-48*(n : ℤ)+28) * getEuler y 2 i
    - (3*(n : ℤ)^2-12*(n : ℤ)+10) * getEuler y 3 i

/-- The scaled descent coefficients, with the first two indices supplied explicitly. -/
def west6Coeffs (n : ℕ) : List ℤ :=
  if n = 4 then [6] else if n = 5 then [6, 60, 120, 60, 6] else
    let u := eulerianCoeffs n
    let v := eulerianCoeffs (n-2)
    let w := eulerianCoeffs (n-3)
    let y := eulerianCoeffs (n-4)
    (List.range n).map (west6Entry n u v w y)

theorem west6Coeffs_length {n : ℕ} (hn : 6 ≤ n) :
    (west6Coeffs n).length = n := by
  simp [west6Coeffs, show n ≠ 4 by omega, show n ≠ 5 by omega]

/-- Six times Zhang–Kitaev's descent polynomial along the `n - 4` diagonal. -/
noncomputable def west6Poly (n : ℕ) : Polynomial ℝ := coeffListPoly (west6Coeffs n)

theorem coeff_west6Poly (n i : ℕ) :
    (west6Poly n).coeff i = ((west6Coeffs n).getD i 0 : ℝ) :=
  coeff_coeffListPoly _ _

theorem west6Poly_natDegree_le {n : ℕ} (hn : 6 ≤ n) :
    (west6Poly n).natDegree ≤ n-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_west6Poly, List.getD_eq_default _ _ (by rw [west6Coeffs_length hn]; omega)]
  simp

end KiwiLean.Wave56_7
