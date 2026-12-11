import KiwiLean.WestDiagonal.WestEGF
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
local notation "A" => westEulerianEGF
local notation "op" => westEGFIndex
local notation "Cps" => PowerSeries.C

noncomputable def westFormulaEGF : P :=
  let f₂ := (westDeriv^[6]) A
  let f₃ := (westDeriv^[5]) A
  let f₄ := (westDeriv^[4]) A
  Cps (26*X) * f₂ +
  Cps (X*(X+1)) * (Cps 15 * op f₃ - Cps 30 * f₃) +
  Cps (X^3+X) * (Cps 3 * op (op f₄) - Cps 12 * op f₄ + Cps 10 * f₄) +
  Cps (X^2) * (Cps 12 * op (op f₄) - Cps 48 * op f₄ + Cps 28 * f₄)

theorem westFormula_extract (h : Cps (6 : R) * westBadEGF = westFormulaEGF)
    (n : ℕ) (hn : 8 ≤ n) :
    C (6 : ℝ) * westDescentPoly n (n - 4) =
      C (6 : ℝ) * eulerianDescentPoly n
        - C (26 : ℝ) * X * eulerianDescentPoly (n - 2)
        - C (15 * (n : ℝ) - 30) * X * (X+1) * eulerianDescentPoly (n - 3)
        - (C (3 * (n : ℝ)^2 - 12 * n + 10) * (X^3+X)
          + C (12 * (n : ℝ)^2 - 48 * n + 28) * X^2) * eulerianDescentPoly (n - 4) := by
  let m := n-8
  have E₀ : m+8 = n := by omega
  have E₂ : m+6 = n-2 := by omega
  have E₃ : m+5 = n-3 := by omega
  have E₄ : m+4 = n-4 := by omega
  have H := congrArg (fun p : P => PowerSeries.coeff m p) h
  have hBad : PowerSeries.coeff m westBadEGF =
      ((m.factorial:ℝ)⁻¹) • (eulerianDescentPoly n - westDescentPoly n (n-4)) := by
    dsimp [westBadEGF,westWeightEGF]
    rw [PowerSeries.coeff_mk,E₀]
    rw [E₄]
  simp only [westFormulaEGF, map_add (PowerSeries.coeff m), map_sub (PowerSeries.coeff m),
    PowerSeries.coeff_C_mul, westEGFIndex_coeff, westEulerianEGF,
    westWeightEGF_deriv_coeff, hBad, E₂, E₃, E₄] at H
  have hc : (m:R) + 8 = C (n:ℝ) := by
    calc
      (m:R) + 8 = ((m+8 : ℕ) : R) := by norm_cast
      _ = (n:R) := by rw [E₀]
      _ = C (n:ℝ) := (map_natCast C n).symm
  rw [hc] at H
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hp : C ((m.factorial : ℝ)⁻¹) ≠ (0:R) := by
    exact fun h => (inv_ne_zero hf) (Polynomial.C_eq_zero.mp h)
  apply mul_left_cancel₀ hp
  simp only [Algebra.smul_def,Polynomial.algebraMap_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] at H ⊢
  linear_combination -H

#print axioms westFormula_extract
end KiwiLean.Wave56_7
