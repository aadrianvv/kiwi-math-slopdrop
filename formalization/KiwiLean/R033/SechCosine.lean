import KiwiLean.R033.SechBeta
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The Fourier cosine transform of the continuous jump density for the discrete sign kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Real Filter
open scoped Topology Real

def sechDensity (x : ℝ) := (2 * π * Real.cosh (x/2))⁻¹

theorem sech_character (s : ℝ) :
    (∫ x : ℝ, (↑(sechDensity x) : ℂ) * Complex.exp (↑x * ↑s * Complex.I)) =
      (Real.cosh (π*s) : ℂ)⁻¹ := by
  let a : ℂ := 1/2 + s * Complex.I
  let g := fun y : ℝ => (y:ℂ)^(a-1) * (1-(y:ℂ))^(1-a-1)
  have changeVar := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    Real.sigmoid_injective.injOn g
  rw [Set.image_univ, Real.range_sigmoid, setIntegral_univ] at changeVar
  have H := sech_beta_value s
  change Complex.betaIntegral a (1-a) = _ at H
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,changeVar] at H
  calc
    _ = (↑π : ℂ)⁻¹ * ∫ x : ℝ, |Real.sigmoid x * (1-Real.sigmoid x)| •
        g (Real.sigmoid x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hy : 0 < 1 - Real.sigmoid x := by rw [←sigmoid_neg]; exact sigmoid_pos _
      dsimp only
      rw [abs_of_pos (mul_pos (sigmoid_pos _) hy)]
      unfold g a
      rw [sech_beta_pull,←mul_assoc]
      unfold sechDensity
      push_cast
      congr 1
      simp only [mul_inv]
      ring
    _ = _ := by
      rw [H]
      have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp

theorem sech_cosine (s : ℝ) :
    (∫ x : ℝ, sechDensity x * Real.cos (x*s)) = (Real.cosh (π*s))⁻¹ := by
  let f := fun x : ℝ => (↑(sechDensity x) : ℂ) * Complex.exp (↑x * ↑s * Complex.I)
  have int : Integrable f := by
    by_contra fail
    have H := sech_character s
    rw [integral_undef fail] at H
    exact (inv_ne_zero (show (Real.cosh (π*s) : ℂ) ≠ 0 by
      exact_mod_cast (Real.cosh_pos _).ne')) H.symm
  have H := integral_re int
  rw [show (∫ x, f x) = _ from sech_character s,←Complex.ofReal_inv] at H
  change (∫ x, (f x).re) = (Real.cosh (π*s))⁻¹ at H
  simpa [f,←Complex.ofReal_mul,Complex.exp_mul_I,←Complex.ofReal_cos,
    ←Complex.ofReal_sin] using H

#print axioms sech_cosine
end KiwiLean.R033
