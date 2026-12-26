import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! The beta integral on the vertical line through one half, in logistic coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Real Filter
open scoped Topology Real

theorem sech_beta_value (s : ℝ) :
    let a : ℂ := 1/2 + s * Complex.I
    Complex.betaIntegral a (1-a) = (π:ℂ) / Real.cosh (π*s) := by
  intro a
  have ap : 0 < a.re := by simp [a]
  have bp : 0 < (1-a).re := by simp [a]; norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ap bp,
    add_sub_cancel,Complex.Gamma_one,div_one,Complex.Gamma_mul_Gamma_one_sub]
  rw [show (π:ℂ)*a = (π*s:ℝ) * Complex.I + (π:ℂ)/2 by unfold a; push_cast; ring,
    Complex.sin_add_pi_div_two,Complex.cos_mul_I,Complex.ofReal_cosh]

theorem logistic_beta_factor {x : ℝ} (xp : 0 < x) (a : ℂ) :
    (x:ℂ) * (x:ℂ)^(a-1) = Complex.exp (Real.log x * a) := by
  have nz : (x:ℂ) ≠ 0 := by exact_mod_cast xp.ne'
  rw [Complex.cpow_def_of_ne_zero nz,Complex.ofReal_log xp.le,
    show Complex.log x * ((a:ℂ)-1) = Complex.log x * a - Complex.log x by ring,
    Complex.exp_sub,Complex.exp_log nz]
  field_simp

theorem logistic_sech (x : ℝ) :
    Real.sigmoid x * Real.exp (-(x/2)) = (2 * Real.cosh (x/2))⁻¹ := by
  have E : Real.exp (-x) = Real.exp (-(x/2))^2 := by
    rw [←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [Real.sigmoid_def,E,Real.cosh_eq,Real.exp_neg]
  field_simp

theorem sech_beta_pull (x s : ℝ) :
    let a : ℂ := 1/2 + s * Complex.I
    let y := Real.sigmoid x
    (y * (1-y)) • ((y:ℂ)^(a-1) * (1-(y:ℂ))^(1-a-1)) =
      (↑((2*Real.cosh (x/2))⁻¹) : ℂ) * Complex.exp (↑x * ↑s * Complex.I) := by
  intro a y
  have yp : 0 < y := sigmoid_pos x
  have yp' : 0 < 1-y := by rw [←sigmoid_neg]; exact sigmoid_pos _
  have logeq : Real.log (1-y) = Real.log y - x := by
    rw [show 1-y = y * Real.exp (-x) by
      unfold y; rw [sigmoid_mul_rexp_neg,sigmoid_neg],Real.log_mul yp.ne' (Real.exp_pos _).ne',
      Real.log_exp,sub_eq_add_neg]
  rw [Complex.real_smul,Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.ofReal_one,mul_mul_mul_comm,logistic_beta_factor yp,logistic_beta_factor yp',logeq,← Complex.exp_add]
  rw [show (↑(Real.log y):ℂ)*a + ↑(Real.log y - x)*(1-a) =
    ↑(Real.log y) + ↑(-(x/2)) + ↑x * ↑s * Complex.I by unfold a; push_cast; ring]
  rw [Complex.exp_add,Complex.exp_add,← Complex.ofReal_exp,← Complex.ofReal_exp,
    Real.exp_log yp,← Complex.ofReal_mul,logistic_sech]

#print axioms sech_beta_pull
end KiwiLean.R033
