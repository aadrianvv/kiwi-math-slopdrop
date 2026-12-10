module

public import KiwiLean.Audit1_1Triangles
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite moments to which the Poisson–Bessel estimates apply. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset
open scoped ComplexConjugate

/-- The Poisson–Bessel moment, truncated to the pairs with nonnegative remainder. -/
noncomputable def triangularMoment (ζ : ℂ) (j n : ℕ) : ℂ :=
  ∑ a ∈ triangularPairs n, ζ^(triangular a.1+triangular a.2) *
    ((n-triangular a.1-triangular a.2 : ℕ) : ℂ)^j

noncomputable def momentScale (n k : ℕ) : ℝ := ((n:ℝ)+1/4)^((k:ℝ)/4)

theorem momentScale_nonneg (n k : ℕ) : 0 ≤ momentScale n k :=
  Real.rpow_nonneg (by positivity) _

/-- The analytic inputs, stated on the literal triangular moments used by the convolution. -/
structure PoissonMomentBounds : Prop where
  neg_one : ∀ n : ℕ, 9500 ≤ n → ‖triangularMoment (-1) 1 n‖ ≤ 3*momentScale n 3
  neg_two : ∀ n : ℕ, 9500 ≤ n → ‖triangularMoment (-1) 2 n‖ ≤ (8/5)*momentScale n 5
  neg_three : ∀ n : ℕ, 9500 ≤ n → ‖triangularMoment (-1) 3 n‖ ≤ (11/5)*momentScale n 7
  imag_one : ∀ n : ℕ, 9500 ≤ n → ‖triangularMoment Complex.I 1 n‖ ≤ 30*momentScale n 3
  neg_four : ∀ n : ℕ, 9500 ≤ n →
    (99/100 : ℝ) ≤ Real.cos (Real.pi * Real.sqrt ((n:ℝ)+1/4)-11*Real.pi/4) →
    (43/10000)*momentScale n 9 ≤ (triangularMoment (-1) 4 n).re/576

/-- The same moment with the phase applied to the residual exponent. -/
noncomputable def residualMoment (ζ : ℂ) (j n : ℕ) : ℝ :=
  ∑ a ∈ triangularPairs n,
    (ζ^(n-triangular a.1-triangular a.2)).re * (n-triangular a.1-triangular a.2 : ℕ)^j

theorem residualMoment_eq (ζ : ℂ) (j n : ℕ) (hζ : ‖ζ‖ = 1) :
    residualMoment ζ j n = (ζ^n * conj (triangularMoment ζ j n)).re := by
  have he :
      (∑ a ∈ triangularPairs n, ζ^(n-triangular a.1-triangular a.2) *
        ((n-triangular a.1-triangular a.2 : ℕ) : ℂ)^j) =
        ζ^n * conj (triangularMoment ζ j n) := by
    rw [triangularMoment, map_sum, mul_sum]
    apply sum_congr rfl
    intro a ha
    let k := triangular a.1+triangular a.2
    let h := n-triangular a.1-triangular a.2
    have hsum : h+k = n := by
      have hle := mem_triangularPairs.mp ha
      dsimp only [h, k]
      omega
    change ζ^h * (h:ℂ)^j = ζ^n * conj (ζ^k * (h:ℂ)^j)
    have hunit : ζ^k * conj (ζ^k) = 1 := by
      simp only [Complex.mul_conj', norm_pow, hζ, one_pow, Complex.ofReal_one]
    rw [map_mul, show conj ((h:ℂ)^j) = (h:ℂ)^j by simp, ← hsum, pow_add]
    calc
      _ = ζ^h * (1:ℂ) * (h:ℂ)^j := by ring
      _ = ζ^h * (ζ^k * conj (ζ^k)) * (h:ℂ)^j := by rw [hunit]
      _ = _ := by ring
  rw [← he, residualMoment]
  change _ = Complex.reAddGroupHom (∑ a ∈ triangularPairs n,
    ζ^(n-triangular a.1-triangular a.2) * ((n-triangular a.1-triangular a.2 : ℕ) : ℂ)^j)
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  let h := n-triangular a.1-triangular a.2
  change (ζ^h).re * (h:ℝ)^j = (ζ^h * (h:ℂ)^j).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem abs_residualMoment_le (ζ : ℂ) (j n : ℕ) (hζ : ‖ζ‖ = 1) :
    |residualMoment ζ j n| ≤ ‖triangularMoment ζ j n‖ := by
  rw [residualMoment_eq ζ j n hζ]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul, norm_pow, hζ, one_pow, Complex.norm_conj, one_mul]

theorem residualMoment_neg_one (j n : ℕ) :
    residualMoment (-1) j n = (-1:ℝ)^n * (triangularMoment (-1) j n).re := by
  rw [residualMoment_eq (-1) j n (by simp)]
  rw [show (-1:ℂ)^n = (((-1:ℝ)^n : ℝ):ℂ) by simp [Complex.ofReal_pow]]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.conj_re]

end KiwiLean.Audit1_1

#print axioms KiwiLean.Audit1_1.residualMoment_eq
#print axioms KiwiLean.Audit1_1.abs_residualMoment_le
#print axioms KiwiLean.Audit1_1.residualMoment_neg_one
