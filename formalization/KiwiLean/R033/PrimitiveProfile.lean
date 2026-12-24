import KiwiLean.R033.NoiseGram
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Genuine deterministic integration-by-parts bound on a block of the
Kac white-noise integral, in terms of its primitive alone. The unsymmetric
exponents (2 to the left, 1/2 to the right) are the ones needed for
the rare-conditioning proof, not a feature of an arbitrary model kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
theorem pulse_nonneg (t y:ℝ):0≤pulse t y:=by unfold pulse;positivity
theorem pulse_endpoint_balance (a b t:ℝ):
    pulse t b+exp (-t)*(∫y in a..b,pulse t y) = pulse t a:=by
  have C:Continuous (pulse t):=by unfold pulse;fun_prop
  have d(y:ℝ):HasDerivAt (pulse t) ((-exp (-t))*pulse t y) y:=by
    convert! (((hasDerivAt_id y).const_mul (-exp (-t))).exp.const_mul (sqrt 2*exp (-t/2))) using 1
    unfold pulse
    dsimp only [id_eq]
    ring
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun y _=>d y)
    ((continuous_const.mul C).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at I
  linarith only [I]

def primitiveOutput (a b t:ℝ) (W:ℝ→ℝ):ℝ:=pulse t b*W b+exp (-t)*(∫y in a..b,pulse t y*W y)
theorem primitiveOutput_le {a b M:ℝ} (ab:a≤b) (t:ℝ) (W:ℝ→ℝ) (cw:Continuous W)
    (bound:∀y∈Icc a b,|W y|≤M):
    |primitiveOutput a b t W|≤pulse t a*M:=by
  have C:Continuous (pulse t):=by unfold pulse;fun_prop
  have H:|∫y in a..b,pulse t y*W y|≤(∫y in a..b,pulse t y)*M:=by
    rw [←intervalIntegral.integral_mul_const]
    apply (intervalIntegral.abs_integral_le_integral_abs ab).trans
    apply intervalIntegral.integral_mono_on ab ((C.mul cw).abs.intervalIntegrable a b) ((C.mul continuous_const).intervalIntegrable a b)
    intro y hy
    change |pulse t y*W y|≤pulse t y*M
    rw [abs_mul,abs_of_nonneg (pulse_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (bound y hy) (pulse_nonneg _ _)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (pulse_nonneg _ _),abs_of_pos (exp_pos _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (bound b ⟨ab,le_rfl⟩) (pulse_nonneg _ _))
    (mul_le_mul_of_nonneg_left H (exp_pos _).le)).trans_eq
  rw [←pulse_endpoint_balance a b t]
  ring

def blockProfile (s t:ℝ):ℝ:=if s≤t then exp (-(t-s)/2) else exp (-2*(s-t))
theorem normalized_pulse_bound {q:ℝ} (hq:0<q) (t:ℝ):
    pulse t q*sqrt q ≤ sqrt 2* blockProfile (log q) t:=by
  have s:exp (log q/2)=√q:=by rw [exp_half,exp_log hq]
  have z:exp (log q-t)=exp (-t)*q:=by rw [sub_eq_add_neg,exp_add,exp_log hq,mul_comm]
  have eq:pulse t q*sqrt q = sqrt 2*exp ((log q-t)/2-exp (log q-t)):=by
    unfold pulse;rw [←s,z]
    rw [show (log q-t)/2-exp (-t)*q=(-t/2)+(-exp (-t)*q)+(log q/2) by ring,exp_add,exp_add];ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  unfold blockProfile
  split_ifs with h
  · apply exp_le_exp.mpr
    linarith only [exp_pos (log q-t)]
  · apply exp_le_exp.mpr
    have d:0≤log q-t:=sub_nonneg.mpr (le_of_not_ge h)
    have n:(5/2:ℝ)≤exp 1:=by linarith only [Real.exp_one_gt_d9]
    linarith only [(mul_le_mul_of_nonneg_right n d).trans (exp_one_mul_le_exp (x:=log q-t))]
#print axioms primitiveOutput_le
#print axioms normalized_pulse_bound
end KiwiLean.R033
