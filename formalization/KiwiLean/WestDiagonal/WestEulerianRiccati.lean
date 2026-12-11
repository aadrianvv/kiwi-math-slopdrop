import KiwiLean.WestDiagonal.WestEulerianSplit
import KiwiLean.WestDiagonal.WestEGFConvolution

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "E" => eulerianDescentPoly
local notation "x" => (PowerSeries.C (Polynomial.X : R))

theorem west_eulerian_zero : E 0 = 1 := by
  simp [eulerianDescentPoly,westPermutations,westDescents]

theorem westEulerianRightEGF :
    1-x+x*A = westWeightEGF (fun j => westBoundaryFactor j * E j) := by
  apply PowerSeries.ext
  intro j
  unfold westEulerianEGF
  rw [map_add,map_sub,PowerSeries.coeff_C_mul,westEGF_coeff,westEGF_coeff]
  cases j with
  | zero => simp [westBoundaryFactor,west_eulerian_zero]
  | succ j =>
    simp [westBoundaryFactor,PowerSeries.coeff_one,
      Algebra.smul_def,mul_left_comm]

theorem westEulerianRiccati : westDeriv A = A * (1-x+x*A) := by
  rw [westEulerianRightEGF,westEulerianEGF,westEGF_mul]
  apply PowerSeries.ext
  intro n
  have H := westWeightEGF_deriv_coeff E n 1
  simp only [Function.iterate_one] at H
  rw [H,westEGF_coeff,westChooseConv,← westEulerian_binomial_recurrence]

#print axioms westEulerianRiccati
end KiwiLean.Wave56_7
