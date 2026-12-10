module

public import KiwiLean.Audit1_1Constants
public import KiwiLean.Audit1_1MomentDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic normalization of the radial Bessel envelope at a nonzero frequency. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Real

/-- The amplitude of the radial transform before the Poisson normalization. -/
noncomputable def radialBesselEnvelope (j : ℕ) (y ρ : ℝ) : ℝ :=
  (j.factorial : ℝ) / π^j * (√(2*y))^(j+1) * ρ^(-(j : ℝ)-1) *
    √(2/(π*(2*π*√(2*y)*ρ)))

private theorem bessel_sqrt_factor {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    √(2/(π*(2*π*R*ρ))) = 1/(π*√R*√ρ) := by
  have he : 2/(π*(2*π*R*ρ)) = 1/(π*π*R*ρ) := by
    field_simp
  rw [he, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (by positivity : 0 ≤ π*π*R) ρ,
    Real.sqrt_mul (by positivity : 0 ≤ π*π) R, Real.sqrt_mul_self Real.pi_pos.le]

private theorem power_div_sqrt {R : ℝ} (hR : 0 < R) (j : ℕ) :
    R^(j+1)/√R = (√R)^(2*j+1) := by
  calc
    _ = ((√R)^2)^(j+1)/√R := by rw [Real.sq_sqrt hR.le]
    _ = _ := by
      rw [← pow_mul, show 2*(j+1) = (2*j+1)+1 by omega, pow_succ,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hR).ne']

private theorem sqrt_sqrt_two_mul {y : ℝ} (hy : 0 < y) :
    √(√(2*y)) = z₂ * y^(1/4 : ℝ) := by
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)) y,
    Real.sqrt_mul (Real.sqrt_nonneg _) (√y)]
  change z₂ * √(√y) = _
  rw [Real.sqrt_eq_rpow (√y), Real.sqrt_eq_rpow y, ← Real.rpow_mul hy.le]
  norm_num

private theorem radial_radius_power (j : ℕ) {y : ℝ} (hy : 0 < y) :
    (√(2*y))^(j+1)/√(√(2*y)) = z₂^(2*j+1) * y^(((2*j+1 : ℕ) : ℝ)/4) := by
  rw [power_div_sqrt (by positivity) j, sqrt_sqrt_two_mul hy, mul_pow,
    ← Real.rpow_natCast (y^(1/4:ℝ)) (2*j+1), ← Real.rpow_mul hy.le]
  congr 2
  ring

private theorem radial_frequency_power (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ^(-(j:ℝ)-1)/√ρ = ρ^(-((j:ℝ)+3/2)) := by
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
  congr 1
  ring

/-- The same single-frequency amplitude in fourth-root form. -/
theorem radialBesselEnvelope_eq (j : ℕ) {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) :
    radialBesselEnvelope j y ρ =
      ((j.factorial : ℝ) * z₂^(2*j+1) / π^(j+1)) *
        y^(((2*j+1 : ℕ) : ℝ)/4) * ρ^(-((j:ℝ)+3/2)) := by
  have hR : 0 < √(2*y) := by positivity
  unfold radialBesselEnvelope
  rw [bessel_sqrt_factor hR hρ]
  calc
    _ = ((j.factorial:ℝ)/π^(j+1)) *
        ((√(2*y))^(j+1)/√(√(2*y))) * (ρ^(-(j:ℝ)-1)/√ρ) := by
      rw [pow_succ π j]
      field_simp
    _ = _ := by
      rw [radial_radius_power j hy, radial_frequency_power j hρ]
      ring

/-- The factor `2^(-j-1)` from the minus-one phase produces the exact
constant used in the real moment bounds. -/
theorem radialBesselEnvelope_neg_one (j n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    radialBesselEnvelope j ((n:ℝ)+1/4) ρ / 2^(j+1) =
      fourierC j * momentScale n (2*j+1) * ρ^(-((j:ℝ)+3/2)) := by
  rw [radialBesselEnvelope_eq j (by positivity) hρ]
  unfold fourierC momentScale
  ring

/-- The `j=1` amplitude with the factor `1/8` for the imaginary phases. -/
theorem radialBesselEnvelope_imag (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    radialBesselEnvelope 1 ((n:ℝ)+1/4) ρ / 8 =
      (z₂^3/(8*π^2)) * momentScale n 3 * ρ^(-(5/2:ℝ)) := by
  rw [radialBesselEnvelope_eq 1 (by positivity) hρ]
  norm_num [momentScale]
  ring

#print axioms radialBesselEnvelope_neg_one
#print axioms radialBesselEnvelope_imag

end KiwiLean.Audit1_1
