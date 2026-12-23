import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import KiwiLean.S0002.EuclideanPerturbation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real
open scoped InnerProductSpace
def orbitPoint (e g : E) (t : ℝ) : E := cos t • e+sin t • g
def orbitVelocity (e g : E) (t : ℝ) : E := (-sin t) • e+cos t • g
@[simp] theorem shift_point (e g : E) (t : ℝ) : orbitPoint e g (t+π/2)=orbitVelocity e g t := by
  simp [orbitPoint,orbitVelocity,cos_add,sin_add]
theorem deriv_point (e g : E) (t : ℝ) :
    HasDerivAt (orbitPoint e g) (orbitVelocity e g t) t :=
  ((hasDerivAt_cos t).smul_const e).add ((hasDerivAt_sin t).smul_const g)
theorem deriv_velocity (e g : E) (t : ℝ) :
    HasDerivAt (orbitVelocity e g) (-orbitPoint e g t) t := by
  apply ((((hasDerivAt_sin t).neg).smul_const e).add ((hasDerivAt_cos t).smul_const g)).congr_deriv
  simp [orbitPoint,neg_smul,add_comm]

theorem orbit_unit (e g : E) (he : ‖e‖=1) (hg : ‖g‖=1) (ho : ⟪e,g⟫_ℝ=0) (t : ℝ) :
    ‖orbitPoint e g t‖=1 ∧ ‖orbitVelocity e g t‖=1 := by
  have P (u v : ℝ) (h : u^2+v^2=1) : ‖u•e+v•g‖=1 := by
    have H := norm_add_sq_real (u•e) (v•g)
    rw [real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,he,hg,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs] at H
    nlinarith only [H,h,norm_nonneg (u•e+v•g)]
  constructor
  · exact P _ _ (by nlinarith [sin_sq_add_cos_sq t])
  · exact P _ _ (by nlinarith [sin_sq_add_cos_sq t])
/-- The order ε integral is zero on *every* reference circle, not only
for selected frames or a formal Fourier integrand. -/
theorem orbit_first_integral_zero (F : E→ℝ) (hF : Continuous F) (e g : E) :
    (∫ t in (0:ℝ)..2*π,F (orbitPoint e g t)-F (orbitVelocity e g t))=0 := by
  let f (t : ℝ) := F (orbitPoint e g t)
  have hc : Continuous f := hF.comp (by unfold orbitPoint;fun_prop)
  have hp : Function.Periodic f (2*π) := by
    intro x; simp [f,orbitPoint,cos_add_two_pi,sin_add_two_pi]
  have sh : (fun t ↦ F (orbitVelocity e g t))=fun t ↦ f (t+π/2) := by
    funext t;simp [f]
  have vv : Continuous (fun t ↦ F (orbitVelocity e g t)) := hF.comp (by unfold orbitVelocity;fun_prop)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 (2*π)) (vv.intervalIntegrable 0 (2*π))]
  change (∫ t in (0:ℝ)..2*π,f t)-(∫ t in (0:ℝ)..2*π,F (orbitVelocity e g t))=0
  rw [sh,intervalIntegral.integral_comp_add_right];apply sub_eq_zero.mpr
  simpa only [zero_add,add_comm (2*π) (π/2)] using hp.intervalIntegral_add_eq 0 (π/2)

#print axioms deriv_point
#print axioms deriv_velocity
#print axioms orbit_first_integral_zero
end
end KiwiLean.S0002.PhysicalFourier
