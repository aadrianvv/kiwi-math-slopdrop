import KiwiLean.R033.SechCosine
import KiwiLean.R033.SechGrid

/-! The sign correlations are values of a smooth primitive for the jump density on the nonnegative axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def jumpTail (x : ℝ) := 1 - (2/π) * arctan (sinh (x/2))

theorem sechDensity_cont : Continuous sechDensity := by
  unfold sechDensity
  exact ((continuous_const.mul (continuous_cosh.comp (continuous_id.div_const 2))).inv₀
    (fun x => (mul_pos (by positivity) (cosh_pos _)).ne'))

theorem sechDensity_pos (x : ℝ) : 0 < sechDensity x :=
  inv_pos.mpr (mul_pos (by positivity) (cosh_pos _))

theorem jumpTail_alpha {h : ℝ} (hp : 0 ≤ h) (n : ℕ) :
    jumpTail (n*h) = sechAlpha h n := by
  have pos : 0 ≤ (n:ℝ)*h/2 := by positivity
  have sq : Real.sqrt (1 + sinh (n*h/2)^2) = cosh (n*h/2) := by
    rw [← cosh_sq',Real.sqrt_sq (cosh_pos _).le]
  rw [jumpTail,sechAlpha,arctan_eq_arccos (sinh_nonneg_iff.mpr pos),
    sq,arcsin_eq_pi_div_two_sub_arccos]
  field_simp

theorem jumpTail_deriv (x : ℝ) : HasDerivAt jumpTail (-2 * sechDensity x) x := by
  have d := ((((hasDerivAt_id' x).div_const 2).sinh.arctan).const_mul (2/π)).const_sub 1
  unfold jumpTail
  convert d using 1
  unfold sechDensity
  rw [←cosh_sq']
  have pc := cosh_pos (x/2)
  field_simp

theorem jumpTail_neg (x : ℝ) : jumpTail (-x) = 2 - jumpTail x := by
  rw [jumpTail,jumpTail,neg_div,sinh_neg,arctan_neg]
  ring

theorem jump_mass (x y : ℝ) :
    (∫ t in x..y, sechDensity t) = (jumpTail x - jumpTail y)/2 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=jumpTail) (a:=x) (b:=y) (f':=fun t => -2 * sechDensity t)
    (fun t _ => jumpTail_deriv t)
    ((continuous_const.mul sechDensity_cont).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at H
  linarith

#print axioms jump_mass
end KiwiLean.R033
