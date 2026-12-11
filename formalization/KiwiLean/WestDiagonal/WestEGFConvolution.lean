import KiwiLean.WestDiagonal.WestEGF
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

namespace KiwiLean.Wave56_7

open Polynomial
open scoped BigOperators

local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R

theorem westEGF_coeff (f : Nat → R) (n : Nat) :
    PowerSeries.coeff n (westWeightEGF f) = ((n.factorial:ℝ)⁻¹) • f n :=
  PowerSeries.coeff_mk _ _

noncomputable def westChooseConv (f g : Nat → R) (n : Nat) : R :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : R) * f i * g (n-i)

theorem westEGF_mul (f g : Nat → R) :
    westWeightEGF f * westWeightEGF g = westWeightEGF (westChooseConv f g) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,westEGF_coeff,westChooseConv]
  simp only [westEGF_coeff,Algebra.smul_def,Polynomial.algebraMap_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hn : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n-i).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have E₀ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have E₁ : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have E₂ : ((n-i).factorial : ℝ) ≠ 0 := by exact_mod_cast (n-i).factorial_ne_zero
  have hc' : (i.factorial : ℝ)⁻¹ * ((n-i).factorial : ℝ)⁻¹ =
      (n.factorial : ℝ)⁻¹ * n.choose i := by
    field_simp [E₀,E₁,E₂]
    linear_combination -hc
  have H := congrArg (C : ℝ →+* R) hc'
  simp only [map_mul,map_natCast] at H
  linear_combination (f i * g (n-i)) * H

#print axioms westEGF_mul
end KiwiLean.Wave56_7
