import KiwiLean.R400.FixedBoundaryConstants
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual annulus-covering coordinate at radius 23

On the upper half-plane put A(τ)=exp(−i log(39)/π log τ). It lands
in 1<|A|<39. Every point of |z|=23 is reached by the matching
exponential coordinate. Its exact derivative and the imaginary
part of τ give the actual annular density factor B in §3.
-/

namespace KiwiLean.R400.FixedAnnularCoordinate

open Set Complex
open FixedBoundaryConstants
noncomputable section

def sourceAnnulus : Set ℂ := {z | 1<‖z‖ ∧ ‖z‖<39}

def scale : ℝ := Real.log 39/Real.pi

def fromUpper (τ : ℂ) : ℂ :=
  Complex.exp ((-Complex.I*(scale:ℂ))*Complex.log τ)

def circlePhase (z : ℂ) : ℂ :=
  (Complex.I*((Real.pi/Real.log 39:ℝ):ℂ))*Complex.log z

def upperAtCircle (z : ℂ) : ℂ := Complex.exp (circlePhase z)

private theorem log39_pos : 0<Real.log 39 := Real.log_pos (by norm_num)

private theorem scale_pos : 0<scale := div_pos log39_pos Real.pi_pos

private theorem scale_pi : scale*Real.pi = Real.log 39 :=
  div_mul_cancel₀ _ Real.pi_ne_zero

private theorem fromUpper_log_re (τ : ℂ) :
    ((-Complex.I*(scale:ℂ))*Complex.log τ).re = scale*τ.arg := by
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.log_im]
  ring

private theorem arg_pos_of_upper {τ : ℂ} (up : 0<τ.im) : 0<τ.arg := by
  apply lt_of_le_of_ne (Complex.arg_nonneg_iff.2 up.le)
  intro eq
  exact up.ne' (Complex.arg_eq_zero_iff.1 eq.symm).2

theorem fromUpper_in_annulus {τ : ℂ} (up : 0<τ.im) : fromUpper τ ∈ sourceAnnulus := by
  have left : 0<scale*τ.arg := mul_pos scale_pos (arg_pos_of_upper up)
  have right : scale*τ.arg<Real.log 39 := by
    rw [← scale_pi]
    exact mul_lt_mul_of_pos_left (Complex.arg_lt_pi_iff.2 (Or.inr up.ne')) scale_pos
  change 1<‖fromUpper τ‖ ∧ ‖fromUpper τ‖<39
  rw [fromUpper,Complex.norm_exp,fromUpper_log_re]
  constructor
  · simpa only [Real.exp_zero] using Real.exp_lt_exp.2 left
  · simpa only [Real.exp_log (by norm_num : (0:ℝ)<39)] using Real.exp_lt_exp.2 right

theorem fromUpper_analytic {τ : ℂ} (up : 0<τ.im) : AnalyticAt ℂ fromUpper τ :=
  (analyticAt_const.mul (analyticAt_id.clog (Complex.mem_slitPlane_iff.2 (Or.inr up.ne')))).cexp

theorem fromUpper_hasDerivAt {τ : ℂ} (up : 0<τ.im) :
    HasDerivAt fromUpper (fromUpper τ*(-Complex.I*(scale:ℂ))/τ) τ := by
  have branch := Complex.mem_slitPlane_iff.2 (Or.inr up.ne')
  have h := (((hasDerivAt_id τ).clog branch).const_mul (-Complex.I*(scale:ℂ))).cexp
  have h' : HasDerivAt fromUpper _ τ := h
  apply h'.congr_deriv
  unfold fromUpper
  simp only [id_eq,one_div]
  ring

private theorem phase_im_at_circle {z : ℂ} (circle : ‖z‖=23) :
    (circlePhase z).im = Real.pi*Real.log 23/Real.log 39 := by
  unfold circlePhase
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.log_re,circle]
  ring

private theorem phase_bounds :
    0<Real.pi*Real.log 23/Real.log 39 ∧ Real.pi*Real.log 23/Real.log 39<Real.pi := by
  have l23 : 0<Real.log 23 := Real.log_pos (by norm_num)
  have less : Real.log 23 < Real.log 39 := Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨div_pos (mul_pos Real.pi_pos l23) log39_pos, (div_lt_iff₀ log39_pos).2
    (mul_lt_mul_of_pos_left less Real.pi_pos)⟩

theorem upperAtCircle_upper {z : ℂ} (circle : ‖z‖=23) : 0<(upperAtCircle z).im := by
  rw [upperAtCircle,Complex.exp_im,phase_im_at_circle circle]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi phase_bounds.1 phase_bounds.2)

theorem fromUpper_at_circle {z : ℂ} (circle : ‖z‖=23) : fromUpper (upperAtCircle z) = z := by
  have nz : z ≠ 0 := norm_pos_iff.mp (by rw [circle]; norm_num)
  have phase : Complex.log (upperAtCircle z)=circlePhase z := by
    apply Complex.log_exp
    · rw [phase_im_at_circle circle]
      linarith [Real.pi_pos,phase_bounds.1]
    · rw [phase_im_at_circle circle]
      exact phase_bounds.2.le
  unfold fromUpper
  rw [phase]
  have product : (-Complex.I*(scale:ℂ))*circlePhase z=Complex.log z := by
    unfold circlePhase scale
    push_cast
    field_simp [Real.pi_ne_zero,log39_pos.ne']
    simp only [Complex.I_sq, neg_mul, neg_neg, neg_div]
    field_simp [Complex.ofReal_ne_zero.2 log39_pos.ne']
    rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 log39_pos.ne')]
  rw [product,Complex.exp_log nz]

/-- Exact normalized source density: the derivative of the actual
upper-half-plane covering coordinate at a radius-23 preimage. -/
theorem annular_density_identity {z : ℂ} (circle : ‖z‖=23) :
    ‖deriv fromUpper (upperAtCircle z)‖*(upperAtCircle z).im*annularB = 23 := by
  let τ := upperAtCircle z
  have up : 0<τ.im := upperAtCircle_upper circle
  have τpos : 0<‖τ‖ := up.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm τ))
  have read : fromUpper τ=z := fromUpper_at_circle circle
  have imRead : τ.im=‖τ‖*Real.sin (Real.pi*Real.log 23/Real.log 39) := by
    change (Complex.exp (circlePhase z)).im = ‖Complex.exp (circlePhase z)‖*_
    rw [Complex.exp_im,Complex.norm_exp,phase_im_at_circle circle]
  have derNorm : ‖deriv fromUpper τ‖=23*scale/‖τ‖ := by
    rw [(fromUpper_hasDerivAt up).deriv,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos scale_pos,one_mul,read,circle]
  change ‖deriv fromUpper τ‖*τ.im*annularB=23
  rw [derNorm,imRead]
  unfold annularB scale
  have snz := (Real.sin_pos_of_pos_of_lt_pi phase_bounds.1 phase_bounds.2).ne'
  field_simp [τpos.ne',log39_pos.ne',Real.pi_ne_zero,snz]

end
end KiwiLean.R400.FixedAnnularCoordinate
