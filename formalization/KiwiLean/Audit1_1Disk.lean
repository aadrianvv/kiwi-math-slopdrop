module

public import KiwiLean.Audit1_1MomentDefs
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Explicit Bessel terms and Fourier coefficients for the modulated triangular
moments. The Fourier convention is exp(−2πixξ). -/

@[expose] public section
namespace KiwiLean.Audit1_1
open Finset Real

/-- Real part of mathlib's first-kind Bessel function on a positive real argument. -/
noncomputable def realBesselJ (ν : ℕ) (x : ℝ) : ℝ := (Complex.besselJ ν x).re

noncomputable def diskArgument (n : ℕ) (ρ : ℝ) : ℝ :=
  2*π*√(2*((n:ℝ)+1/4))*ρ

/-- The formula for the Fourier transform of the truncated radial power. -/
noncomputable def diskTransform (j n : ℕ) (ρ : ℝ) : ℝ :=
  j.factorial / π^j * (√(2*((n:ℝ)+1/4)))^(j+1) * ρ^(-(j:ℝ)-1) *
    realBesselJ (j+1) (diskArgument n ρ)

/-- One-dimensional Fourier coefficient of i^(T_u) on the shifted period-eight grid. -/
noncomputable def imagFrame (s : ℤ) : ℂ :=
  (∑ u ∈ range 8, Complex.I^(triangular u) *
    Complex.exp (((-2*π*s*((u:ℝ)+1/2)/8:ℝ):ℂ)*Complex.I))/8

theorem norm_imagFrame_le_one (s : ℤ) : ‖imagFrame s‖ ≤ 1 := by
  rw [imagFrame,norm_div]
  have h (u : ℕ) : ‖Complex.I^(triangular u) *
    Complex.exp (((-2*π*s*((u:ℝ)+1/2)/8:ℝ):ℂ)*Complex.I)‖ = 1 := by
    rw [norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_exp_ofReal_mul_I]
  have hb := norm_sum_le (range 8) (fun u : ℕ => Complex.I^(triangular u) *
    Complex.exp (((-2*π*s*((u:ℝ)+1/2)/8:ℝ):ℂ)*Complex.I))
  simp only [h,sum_const,card_range,nsmul_eq_mul,mul_one] at hb
  simpa using (div_le_one_of_le₀ hb (by norm_num : (0:ℝ) ≤ 8))

/-- For an odd lattice coordinate (2a+1)/8, write it as k−s/8 with
0≤s<8. The phase (−1)^k comes from translating by half a lattice unit. -/
noncomputable def imagWeight1 (a : ℤ) : ℂ :=
  let s := (-(2*a+1)) % 8
  (-1:ℂ)^((2*a+1+s)/8) * imagFrame s

noncomputable def imagWeight (a : ℤ×ℤ) : ℂ := imagWeight1 a.1 * imagWeight1 a.2

theorem norm_imagWeight_le_one (a : ℤ×ℤ) : ‖imagWeight a‖ ≤ 1 := by
  have h (k : ℤ) : ‖imagWeight1 k‖ ≤ 1 := by
    simp only [imagWeight1,norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
    exact norm_imagFrame_le_one _
  rw [imagWeight,norm_mul]
  simpa only [one_mul] using mul_le_mul (h a.1) (h a.2) (norm_nonneg _) (by norm_num)

#print axioms norm_imagWeight_le_one
end KiwiLean.Audit1_1
