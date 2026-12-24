module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Fourier coefficients of the radius-23 boundary triangle

The angular boundary term in FIXED-COUNTS.md §3 is 2|t| on
[−π,π], continued periodically. It has mean π and has nonzero
coefficients only at odd frequencies, equal to −4/(π n²).
The two half-intervals are integrated explicitly.
-/

namespace KiwiLean.R400.FixedMajorantTriangleCoefficients

open Set Filter MeasureTheory Complex AddCircle
open scoped Topology Interval ComplexConjugate
noncomputable section

local instance period_pos : Fact (0 < (2*Real.pi:ℝ)) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

def triangleValue (t : ℝ) : ℂ := (2*|t| : ℝ)

def triangle : C(AddCircle (2*Real.pi), ℂ) where
  toFun := AddCircle.liftIoc (2*Real.pi) (-Real.pi) triangleValue
  continuous_toFun := AddCircle.liftIoc_continuous
    (by rw [show -Real.pi+2*Real.pi=Real.pi by ring]; simp [triangleValue])
    ((show Continuous triangleValue by unfold triangleValue; fun_prop).continuousOn)

theorem triangle_coe {t : ℝ} (left : -Real.pi < t) (right : t ≤ Real.pi) :
    triangle (t : AddCircle (2*Real.pi)) = triangleValue t := by
  change AddCircle.liftIoc (2*Real.pi) (-Real.pi) triangleValue (t : AddCircle (2*Real.pi)) =
    triangleValue t
  apply AddCircle.liftIoc_coe_apply
  exact ⟨left, by rwa [show -Real.pi+2*Real.pi=Real.pi by ring]⟩

def frequency (n : ℤ) : ℂ := -(n:ℂ)*Complex.I
def carrier (n : ℤ) (t : ℝ) : ℂ := Complex.exp (frequency n*(t:ℂ))

theorem carrier_fourier (n : ℤ) (t : ℝ) :
    fourier (-n) (t : AddCircle (2*Real.pi)) = carrier n t := by
  rw [fourier_coe_apply, carrier, frequency, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem carrier_continuous (n : ℤ) : Continuous (carrier n) := by unfold carrier; fun_prop

def primitive (n : ℤ) (t : ℝ) : ℂ :=
  carrier n t * ((t:ℂ)/frequency n - 1/(frequency n)^2)

private theorem frequency_ne {n : ℤ} (hn : n ≠ 0) : frequency n ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) Complex.I_ne_zero

private theorem primitive_deriv {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (primitive n) ((t:ℂ)*carrier n t) t := by
  have hExp := (((hasDerivAt_id (t:ℂ)).const_mul (frequency n))).cexp
  have hLin := (((hasDerivAt_id (t:ℂ)).div_const (frequency n))).sub_const (1/(frequency n)^2)
  have combined := hExp.mul hLin
  have d : HasDerivAt (fun z : ℂ =>
      Complex.exp (frequency n*z) * (z/frequency n-1/(frequency n)^2))
      ((t:ℂ)*Complex.exp (frequency n*(t:ℂ))) (t:ℂ) := by
    apply combined.congr_deriv
    simp only [id_eq, mul_one]
    field_simp [frequency_ne hn]
    ring
  exact d.comp_ofReal

private theorem carrier_pi (n : ℤ) : carrier n Real.pi = (-1:ℂ) ^ n := by
  rw [carrier, frequency,
    show -(n:ℂ)*Complex.I*(Real.pi:ℂ) = ((-n:ℤ):ℂ)*((Real.pi:ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]

private theorem carrier_neg_pi (n : ℤ) : carrier n (-Real.pi) = (-1:ℂ) ^ n := by
  rw [carrier, frequency, Complex.ofReal_neg,
    show -(n:ℂ)*Complex.I*(-(Real.pi:ℂ)) = (n:ℂ)*((Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem integral_linear_carrier {n : ℤ} (hn : n ≠ 0) (a b : ℝ) :
    (∫ t in a..b, (t:ℂ)*carrier n t) = primitive n b - primitive n a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv hn t)
    ((Complex.continuous_ofReal.mul (carrier_continuous n)).intervalIntegrable _ _)

private theorem boundary_integral_split (n : ℤ) :
    (∫ t in -Real.pi..Real.pi, carrier n t * triangleValue t) =
      (-2 : ℂ)*(∫ t in -Real.pi..0, (t:ℂ)*carrier n t) +
      (2 : ℂ)*(∫ t in 0..Real.pi, (t:ℂ)*carrier n t) := by
  have full : Continuous (fun t : ℝ => carrier n t*triangleValue t) :=
    (carrier_continuous n).mul (show Continuous triangleValue by unfold triangleValue; fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (full.intervalIntegrable (-Real.pi) 0) (full.intervalIntegrable 0 Real.pi),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [triangleValue, abs_of_nonpos ht.2]
    push_cast
    ring
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    simp only [triangleValue, abs_of_nonneg ht.1]
    push_cast
    ring

private theorem boundary_integral_nonzero {n : ℤ} (hn : n ≠ 0) :
    (∫ t in -Real.pi..Real.pi, carrier n t * triangleValue t) =
      4*((-1:ℂ)^n-1)/(n:ℂ)^2 := by
  rw [boundary_integral_split, integral_linear_carrier hn, integral_linear_carrier hn, primitive,
    primitive, primitive, carrier_pi, carrier_neg_pi]
  have zero : carrier n 0 = 1 := by simp [carrier]
  rw [zero, Complex.ofReal_zero, Complex.ofReal_neg]
  let k : ℂ := (n:ℂ)
  have kn : k ≠ 0 := by dsimp [k]; exact_mod_cast hn
  have a : frequency n = -k*Complex.I := rfl
  have sq : (frequency n)^2 = -k^2 := by
    rw [a, mul_pow, neg_pow_two, Complex.I_sq, mul_neg_one]
  rw [sq]
  have fnz := frequency_ne hn
  change -2 * (1 * (0 / frequency n - 1 / (-k^2)) -
      (-1:ℂ)^n * (-(Real.pi:ℂ) / frequency n - 1 / (-k^2))) +
    2 * ((-1:ℂ)^n * ((Real.pi:ℂ) / frequency n - 1 / (-k^2)) -
      1 * (0 / frequency n - 1 / (-k^2))) = 4*((-1:ℂ)^n-1)/k^2
  field_simp [kn, fnz]
  ring

private theorem integral_linear_complex (a b : ℝ) :
    (∫ t in a..b, (t:ℂ)) = ((b^2-a^2)/2 : ℝ) := by
  have each (t : ℝ) : HasDerivAt (fun t : ℝ => ((t:ℂ)^2)/2) (t:ℂ) t := by
    apply ((((hasDerivAt_id (t:ℂ)).pow 2).div_const 2).comp_ofReal).congr_deriv
    simp
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => each t)
    (Complex.continuous_ofReal.intervalIntegrable a b)
  push_cast
  linear_combination e

private theorem boundary_integral_zero :
    (∫ t in -Real.pi..Real.pi, carrier 0 t * triangleValue t) =
      2*(Real.pi:ℂ)^2 := by
  rw [boundary_integral_split]
  have e (a b : ℝ) : (∫ t in a..b, (t:ℂ)*carrier 0 t) = ((b^2-a^2)/2:ℝ) := by
    simp only [carrier, frequency, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    exact integral_linear_complex a b
  rw [e,e]
  push_cast
  ring

theorem triangle_coeff_eq_integral (n : ℤ) :
    fourierCoeff triangle n = (1/(2*(Real.pi:ℂ))) *
      (∫ t in -Real.pi..Real.pi, carrier n t * triangleValue t) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
    show -Real.pi+2*Real.pi=Real.pi by ring, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  apply intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
  rw [carrier_fourier, triangle_coe ht.1 ht.2, smul_eq_mul]

theorem triangle_coeff_zero : fourierCoeff triangle 0 = (Real.pi:ℂ) := by
  rw [triangle_coeff_eq_integral, boundary_integral_zero]
  field_simp [Real.pi_ne_zero]

theorem triangle_coeff_nonzero {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff triangle n = 2*((-1:ℂ)^n-1)/((Real.pi:ℂ)*(n:ℂ)^2) := by
  rw [triangle_coeff_eq_integral, boundary_integral_nonzero hn]
  have nNZ : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [nNZ, Real.pi_ne_zero]
  ring

end
end KiwiLean.R400.FixedMajorantTriangleCoefficients
