import KiwiLean.R033.HyperbolicGram
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Exact Gram integrals for the truncated white-noise reference in the actual
Kac comparison. The normalization is sqrt(2) times the paper's noise, so
the full stationary variance is exactly one; finite interval deficits
are retained on both sides. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real MeasureTheory Set intervalIntegral

def pulse (t y:ℝ):ℝ := sqrt 2 * exp (-t/2) * exp (-exp (-t)*y)
def decay (s t:ℝ):ℝ := exp (-s)+exp (-t)
def pulseNorm (s t:ℝ):ℝ := 2*exp (-(s+t)/2)
theorem decay_pos (s t:ℝ):0<decay s t:=add_pos (exp_pos _) (exp_pos _)
theorem pulses (s t y:ℝ) : pulse s y*pulse t y = pulseNorm s t*exp (-(decay s t)*y) := by
  have H:exp (-(s+t)/2)=exp (-s/2)*exp (-t/2):=by rw [←exp_add];congr 1;ring
  have G:exp (-(decay s t)*y)=exp (-exp (-s)*y)*exp (-exp (-t)*y):=by
    rw [←exp_add];congr 1;unfold decay;ring
  unfold pulse pulseNorm;rw [H,G]
  have z:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  calc _ = (sqrt 2)^2*(exp (-s/2)*exp (-t/2))*(exp (-exp (-s)*y)*exp (-exp (-t)*y)) := by ring
    _ = _ := by rw [z]

theorem norm_over_rate (s t:ℝ) : pulseNorm s t / decay s t = stationary s t := by
  have A:exp (-(s+t)/2)*exp ((s-t)/2)=exp (-t):=by rw [←exp_add];congr 1;ring
  have B:exp (-(s+t)/2)*exp (-((s-t)/2))=exp (-s):=by rw [←exp_add];congr 1;ring
  have H:pulseNorm s t*cosh ((s-t)/2)=decay s t:=by
    unfold pulseNorm decay;rw [Real.cosh_eq]
    linarith only [A,B]
  unfold stationary;field_simp [(decay_pos s t).ne',(Real.cosh_pos ((s-t)/2)).ne']
  exact H

theorem pulses_integrable (s t a:ℝ) : IntegrableOn (fun y=>pulse s y*pulse t y) (Ioi a) := by
  simp_rw [pulses]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (decay_pos s t)) a).const_mul _

theorem tail_gram (s t a:ℝ) :
    ∫ y in Ioi a,pulse s y*pulse t y = stationary s t * exp (-(decay s t)*a) := by
  simp_rw [pulses]
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos (decay_pos s t)),←norm_over_rate]
  ring

theorem window_gram (s t a b:ℝ) :
    ∫ y in a..b,pulse s y*pulse t y = stationary s t*(exp (-(decay s t)*a)-exp (-(decay s t)*b)) := by
  rw [←integral_Ioi_sub_Ioi' (pulses_integrable s t a) (pulses_integrable s t b),tail_gram,tail_gram]
  ring

theorem full_pulse_gram (s t:ℝ) : ∫ y in Ioi 0,pulse s y*pulse t y = stationary s t := by
  simp [tail_gram]
#print axioms tail_gram
#print axioms window_gram
#print axioms full_pulse_gram
end KiwiLean.R033
