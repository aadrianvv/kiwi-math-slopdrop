import KiwiLean.WestDiagonal.WestSmallCounts
import KiwiLean.WestDiagonal.WestSmallEulerian
import KiwiLean.WestDiagonal.WestSmallChunk
import KiwiLean.WestDiagonal.WestSevenChunk0
import KiwiLean.WestDiagonal.WestSevenChunk1
import KiwiLean.WestDiagonal.WestSevenChunk2
import KiwiLean.WestDiagonal.WestSevenChunk3
import KiwiLean.WestDiagonal.WestSevenChunk4
import KiwiLean.WestDiagonal.WestSevenChunk5
import KiwiLean.WestDiagonal.WestSevenChunk6

namespace KiwiLean.Wave56_7

open Polynomial

theorem westDescentCoeffs_seven_done : westDescentCoeffs 7 3 = [1,91,833,1644,833,91,1] := by
  apply List.ext_getElem
  · simp [westDescentCoeffs]
  · intro j h h'
    have hJ : j < 7 := by simpa [westDescentCoeffs] using h
    simp only [westDescentCoeffs,List.getElem_map,List.getElem_range]
    rw [westSevenChunk_elim]
    have K (i : Nat) :
        westSliceCount 6 i
          (fun w => decide ((westStackSort^[3]) w = List.range' 1 7) && decide (westDescents w = j)) =
        (westSevenSlice i)[j]?.getD 0 := by
      have hR : j < (List.range 7).length := by simpa using hJ
      simp [westSevenSlice,List.getElem?_eq_getElem hR]
    simp_rw [K]
    have HR : List.range 7 = [0,1,2,3,4,5,6] := by decide
    rw [HR]
    interval_cases j <;> norm_num [westSevenChunk0,westSevenChunk1,westSevenChunk2,westSevenChunk3,westSevenChunk4,westSevenChunk5,westSevenChunk6]

private theorem westDescentPoly_getD (n t d : ℕ) (hd : d < max 1 n) :
    (westDescentPoly n t).coeff d =
      ((westDescentCoeffs n t)[d]?.getD 0 : ℝ) := by
  rw [westDescentPoly_coeff,List.getElem?_eq_getElem (by simpa [westDescentCoeffs] using hd)]
  simp only [westDescentCoeffs,List.getElem_map,List.getElem_range,Option.getD_some]


theorem west_small_sortable_6 : westDescentPoly 6 2 = 1 + C 35 * X^1 + C 168 * X^2 + C 168 * X^3 + C 35 * X^4 + C 1 * X^5 := by
  ext d
  by_cases h : d < 6
  · rw [westDescentPoly_getD 6 2 d (by omega),westDescentCoeffs_six]
    interval_cases d <;> norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  · rw [westDescentPoly_coeff_of_ge (by omega) (by omega)]
    have h0 : d ≠ 0 := by omega
    have h1 : 1 ≠ d := by omega
    have h2 : d ≠ 2 := by omega
    have h3 : d ≠ 3 := by omega
    have h4 : d ≠ 4 := by omega
    have h5 : d ≠ 5 := by omega
    simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,h0,h1,h2,h3,h4,h5]


theorem west_small_sortable_7 : westDescentPoly 7 3 = 1 + C 91 * X^1 + C 833 * X^2 + C 1644 * X^3 + C 833 * X^4 + C 91 * X^5 + C 1 * X^6 := by
  ext d
  by_cases h : d < 7
  · rw [westDescentPoly_getD 7 3 d (by omega),westDescentCoeffs_seven_done]
    interval_cases d <;> norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  · rw [westDescentPoly_coeff_of_ge (by omega) (by omega)]
    have h0 : d ≠ 0 := by omega
    have h1 : 1 ≠ d := by omega
    have h2 : d ≠ 2 := by omega
    have h3 : d ≠ 3 := by omega
    have h4 : d ≠ 4 := by omega
    have h5 : d ≠ 5 := by omega
    have h6 : d ≠ 6 := by omega
    simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,h0,h1,h2,h3,h4,h5,h6]

theorem westFormula_four_fourths_small (n : Nat) (hn : 6 ≤ n) (hn' : n < 8) :
    C (6 : ℝ) * westDescentPoly n (n - 4) =
      C (6 : ℝ) * eulerianDescentPoly n
        - C (26 : ℝ) * X * eulerianDescentPoly (n - 2)
        - C (15 * (n : ℝ) - 30) * X * (X+1) * eulerianDescentPoly (n - 3)
        - (C (3 * (n : ℝ)^2 - 12 * n + 10) * (X^3+X)
          + C (12 * (n : ℝ)^2 - 48 * n + 28) * X^2) * eulerianDescentPoly (n - 4) := by
  interval_cases n <;>
    (norm_num [west_small_sortable_6,west_small_sortable_7,west_eulerian_two,
      west_small_eulerian_3,west_small_eulerian_4,west_small_eulerian_5,
      west_small_eulerian_6,west_small_eulerian_7,map_ofNat]; ring)

#print axioms westFormula_four_fourths_small

end KiwiLean.Wave56_7
