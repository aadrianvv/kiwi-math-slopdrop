import KiwiLean.Wave56_7West
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace KiwiLean.Wave56_7

open scoped PowerSeries
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R
noncomputable def westDeriv (f : P) : P := PowerSeries.derivative f
local notation "D" => westDeriv

noncomputable def westWeightEGF (f : ℕ → R) : P :=
  PowerSeries.mk fun n => ((n.factorial : ℝ)⁻¹) • f n

theorem westWeightEGF_deriv_coeff (f : ℕ → R) (n k : ℕ) :
    PowerSeries.coeff n ((D^[k]) (westWeightEGF f)) =
      ((n.factorial : ℝ)⁻¹) • f (n+k) := by
  unfold westDeriv
  rw [PowerSeries.coeff_iterate_derivative,westWeightEGF,PowerSeries.coeff_mk]
  rw [Algebra.smul_def,Algebra.smul_def,← mul_assoc,← map_natCast (algebraMap ℝ R),← map_mul]
  congr 2
  have H := Nat.factorial_mul_ascFactorial n k
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk : (((n+k).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (n+k).factorial_ne_zero
  have HC : (n.factorial : ℝ) * ((n+1).ascFactorial k : ℝ) = ((n+k).factorial : ℝ) := by
    exact_mod_cast H
  field_simp [hn,hk]
  simpa only [mul_comm] using HC

theorem west_EGF_X_D_coeff (f : P) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * D f) = (n : R) * PowerSeries.coeff n f := by
  unfold westDeriv
  rw [mul_comm,← pow_one (PowerSeries.X : P),PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n =>
    simp [PowerSeries.coeff_derivative,mul_comm]

/-- Multiplication of the n+8 indexed EGF coefficient sequence by n+8. -/
noncomputable def westEGFIndex (f : P) : P := PowerSeries.X * D f + PowerSeries.C (8:R) * f

theorem westEGFIndex_coeff (f : P) (n : ℕ) :
    PowerSeries.coeff n (westEGFIndex f) = (n+8 : R) * PowerSeries.coeff n f := by
  unfold westEGFIndex
  rw [map_add,west_EGF_X_D_coeff]
  rw [PowerSeries.coeff_C_mul]
  ring

theorem westEGFIndex_twice_coeff (f : P) (n : ℕ) :
    PowerSeries.coeff n (westEGFIndex (westEGFIndex f)) =
      (n+8 : R)^2 * PowerSeries.coeff n f := by
  rw [westEGFIndex_coeff,westEGFIndex_coeff]
  ring

noncomputable def westEulerianEGF : P := westWeightEGF eulerianDescentPoly

/-- This EGF is indexed by the ordinary letters, excluding the eight markers. -/
noncomputable def westBadEGF : P :=
  westWeightEGF (fun m => eulerianDescentPoly (m+8) - westDescentPoly (m+8) (m+4))

#print axioms westWeightEGF_deriv_coeff
#print axioms westEGFIndex_twice_coeff
end KiwiLean.Wave56_7
