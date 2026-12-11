import KiwiLean.WestDiagonal.WestGapsFactors
import Mathlib.Tactic

namespace KiwiLean.Wave56_7

open Polynomial
local notation "E" => eulerianDescentPoly

theorem west_small_eulerian_3 : E 3 = 1 + C 4 * X^1 + C 1 * X^2 := by
  rw [westEulerian_binomial_recurrence 2]
  norm_num [Finset.sum_range_succ,Nat.choose,map_ofNat,westBoundaryFactor,west_eulerian_zero,west_eulerian_one,west_eulerian_two]
  ring
theorem west_small_eulerian_4 : E 4 = 1 + C 11 * X^1 + C 11 * X^2 + C 1 * X^3 := by
  rw [westEulerian_binomial_recurrence 3]
  norm_num [Finset.sum_range_succ,Nat.choose,map_ofNat,westBoundaryFactor,west_eulerian_zero,west_eulerian_one,west_eulerian_two,west_small_eulerian_3]
  ring
theorem west_small_eulerian_5 : E 5 = 1 + C 26 * X^1 + C 66 * X^2 + C 26 * X^3 + C 1 * X^4 := by
  rw [westEulerian_binomial_recurrence 4]
  norm_num [Finset.sum_range_succ,Nat.choose,map_ofNat,westBoundaryFactor,west_eulerian_zero,west_eulerian_one,west_eulerian_two,west_small_eulerian_3,west_small_eulerian_4]
  ring
theorem west_small_eulerian_6 : E 6 = 1 + C 57 * X^1 + C 302 * X^2 + C 302 * X^3 + C 57 * X^4 + C 1 * X^5 := by
  rw [westEulerian_binomial_recurrence 5]
  norm_num [Finset.sum_range_succ,Nat.choose,map_ofNat,westBoundaryFactor,west_eulerian_zero,west_eulerian_one,west_eulerian_two,west_small_eulerian_3,west_small_eulerian_4,west_small_eulerian_5]
  ring
theorem west_small_eulerian_7 : E 7 = 1 + C 120 * X^1 + C 1191 * X^2 + C 2416 * X^3 + C 1191 * X^4 + C 120 * X^5 + C 1 * X^6 := by
  rw [westEulerian_binomial_recurrence 6]
  norm_num [Finset.sum_range_succ,Nat.choose,map_ofNat,westBoundaryFactor,west_eulerian_zero,west_eulerian_one,west_eulerian_two,west_small_eulerian_3,west_small_eulerian_4,west_small_eulerian_5,west_small_eulerian_6]
  ring
#print axioms west_small_eulerian_7
end KiwiLean.Wave56_7
