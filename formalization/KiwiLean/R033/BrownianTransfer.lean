import KiwiLean.R033.PrimitiveProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Exact action of the Kac readout on the true Brownian covariance
min(y,z)-a. Two such actions give the physical truncated noise Gram
without any derivative or stochastic-integral assumption on sample paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
theorem pulse_y_cont (t:ℝ):Continuous (pulse t):=by unfold pulse;fun_prop

theorem primitiveOutput_ftc (a b t:ℝ) (W V:ℝ→ℝ) (cv:Continuous V)
    (d:∀y,HasDerivAt W (V y) y):
    primitiveOutput a b t W=pulse t a*W a+∫y in a..b,pulse t y*V y:=by
  have cw:Continuous W:=continuous_iff_continuousAt.mpr fun y=>(d y).continuousAt
  have fd(y:ℝ):HasDerivAt (pulse t) ((-exp (-t))*pulse t y) y:=by
    convert! (((hasDerivAt_id y).const_mul (-exp (-t))).exp.const_mul (sqrt 2*exp (-t/2))) using 1
    unfold pulse;dsimp only [id_eq];ring
  have I:=intervalIntegral.integral_deriv_mul_eq_sub (a:=a) (b:=b) (fun y _=>fd y) (fun y _=>d y)
    ((continuous_const.mul (pulse_y_cont t)).intervalIntegrable _ _) (cv.intervalIntegrable _ _)
  have Ia:IntervalIntegrable (fun y=>(-exp (-t))*pulse t y*W y) volume a b:=
    (((continuous_const.mul (pulse_y_cont t)).mul cw).intervalIntegrable a b)
  have Ib:IntervalIntegrable (fun y=>pulse t y*V y) volume a b:=((pulse_y_cont t).mul cv).intervalIntegrable a b
  rw [intervalIntegral.integral_add Ia Ib] at I
  simp_rw [mul_assoc (-exp (-t))] at I
  rw [intervalIntegral.integral_const_mul] at I
  unfold primitiveOutput;linarith only [I]

theorem primitiveOutput_min {a b z:ℝ} (az:a≤z) (zb:z≤b) (t:ℝ):
    primitiveOutput a b t (fun y=>min y z-a)=∫y in a..z,pulse t y:=by
  let f:=fun y:ℝ=>pulse t y*(min y z-a)
  have C:Continuous f:=(pulse_y_cont t).mul ((continuous_id.min continuous_const).sub continuous_const)
  have left:(∫y in a..z,f y)=∫y in a..z,pulse t y*(y-a):=by
    apply intervalIntegral.integral_congr;intro y hy;rw [uIcc_of_le az] at hy;simp [f,min_eq_left hy.2]
  have right:(∫y in z..b,f y)=(∫y in z..b,pulse t y)*(z-a):=by
    rw [←intervalIntegral.integral_mul_const];apply intervalIntegral.integral_congr
    intro y hy;rw [uIcc_of_le zb] at hy;simp [f,min_eq_right hy.1]
  have H:=primitiveOutput_ftc a z t (fun y=>y-a) (fun _=>1) continuous_const (fun y=>(hasDerivAt_id y).sub_const a)
  simp only [sub_self,mul_zero,zero_add,mul_one,primitiveOutput] at H
  have Q:=pulse_endpoint_balance z b t
  change pulse t b*(min b z-a)+exp (-t)*(∫y in a..b,f y)=_
  rw [min_eq_right zb,←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable a z) (C.intervalIntegrable z b),left,right]
  nlinarith only [H,congrArg (fun c:ℝ=>c*(z-a)) Q]

theorem primitiveOutput_twice (a b s t:ℝ):
    primitiveOutput a b s (fun z=>∫y in a..z,pulse t y)=∫y in a..b,pulse s y*pulse t y:=by
  have X:=primitiveOutput_ftc a b s (fun z=>∫y in a..z,pulse t y) (pulse t) (pulse_y_cont t)
    (fun z=>intervalIntegral.integral_hasDerivAt_right ((pulse_y_cont t).intervalIntegrable a z)
      (pulse_y_cont t).stronglyMeasurable.stronglyMeasurableAtFilter (pulse_y_cont t).continuousAt)
  simpa only [intervalIntegral.integral_same,mul_zero,zero_add] using X
#print axioms primitiveOutput_min
#print axioms primitiveOutput_twice
end KiwiLean.R033
