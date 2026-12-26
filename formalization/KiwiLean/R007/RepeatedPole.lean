import KiwiLean.R007.CuspKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! A causal white-noise realization of the Durfee reference covariance.
The state contains both the field and the field derivative plus half its
value; with this normalization the impulse is divided by sqrt 2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set

def velocity (v:ℝ) : ℝ := exp (-v/2)/sqrt 2
def position (v:ℝ) : ℝ := v*velocity v
def evolve (t:ℝ) (s:ℝ×ℝ) : ℝ×ℝ :=
  (exp (-t/2)*(s.1+t*s.2),exp (-t/2)*s.2)

private theorem exp_sep (u t:ℝ) : exp (-(u+t)/2)=exp (-t/2)*exp (-u/2) := by
  rw [←exp_add]
  congr 1
  ring

theorem evolve_add (s t:ℝ) (x:ℝ×ℝ) : evolve (s+t) x=evolve s (evolve t x) := by
  ext <;> simp only [evolve,exp_sep] <;> ring

/-- This is the repeated-pole filter, not an ordinary one-coordinate OU. -/
theorem impulse_shift (u t:ℝ) :
    (position (u+t),velocity (u+t))=evolve t (position u,velocity u) := by
  ext <;> simp only [evolve,velocity,position,exp_sep] <;> ring

private theorem impulse_square (u:ℝ):velocity u*velocity u=(1/2)*exp (-u) := by
  rw [velocity,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2),← exp_add]
  rw [show -u/2+ -u/2= -u by ring]
  ring

private theorem moment_integrable (n:ℕ) :
    IntegrableOn (fun u:ℝ=>exp (-u)*u^n) (Ioi 0) := by
  simpa using Real.GammaIntegral_convergent (s:=(n:ℝ)+1) (by positivity)
private theorem moment (n:ℕ) :
    (∫u:ℝ in Ioi 0,exp (-u)*u^n)=(n.factorial:ℝ) := by
  simpa [Real.Gamma_nat_eq_factorial] using (Real.Gamma_eq_integral (s:=(n:ℝ)+1) (by positivity)).symm

private theorem square_position_fn (u:ℝ) : position u*position u=(1/2)*(exp (-u)*u^2) := by
  unfold position
  calc
    _ = (u*u)*(velocity u*velocity u) := by ring
    _ = _ := by rw [impulse_square];ring
private theorem cross_position_fn (u:ℝ):position u*velocity u=(1/2)*(exp (-u)*u) := by
  rw [position,mul_assoc,impulse_square]
  ring

theorem position_energy : (∫u:ℝ in Ioi 0,position u*position u)=1 := by
  simp_rw [square_position_fn]
  rw [integral_const_mul,moment]
  norm_num
theorem position_velocity : (∫u:ℝ in Ioi 0,position u*velocity u)=1/2 := by
  simp_rw [cross_position_fn]
  rw [integral_const_mul]
  have h := moment 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one] at h
  rw [h,mul_one]
theorem velocity_energy : (∫u:ℝ in Ioi 0,velocity u*velocity u)=1/2 := by
  simp_rw [impulse_square]
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem causal_covariance (t:ℝ) (ht:0≤t) :
    (∫u:ℝ in Ioi 0,position u*position (u+t))=covariance t := by
  have E (u:ℝ) : position u*position (u+t)=exp (-t/2)*(position u*position u+t*(position u*velocity u)):=by
    have H:=congrArg Prod.fst (impulse_shift u t)
    change position (u+t)=exp (-t/2)*(position u+t*velocity u) at H
    rw [H]
    ring
  have i2 : IntegrableOn (fun u:ℝ=>position u*position u) (Ioi 0) := by
    simp_rw [square_position_fn]
    exact (moment_integrable 2).const_mul _
  have i1 : IntegrableOn (fun u:ℝ=>position u*velocity u) (Ioi 0) := by
    simp_rw [cross_position_fn]
    have H : IntegrableOn (fun u:ℝ=>exp (-u)*u) (Ioi 0) := by
      simpa only [pow_one] using moment_integrable 1
    exact H.const_mul _
  simp_rw [E]
  rw [integral_const_mul,integral_add i2 (i1.const_mul t),integral_const_mul,position_energy,position_velocity]
  simp only [covariance,abs_of_nonneg ht]
  ring

#print axioms impulse_shift
#print axioms evolve_add
#print axioms position_energy
#print axioms causal_covariance
end KiwiLean.R007.Gaussian
