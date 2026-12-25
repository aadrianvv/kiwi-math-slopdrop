import KiwiLean.R033.RightSmoothLoad
import KiwiLean.R033.TruncatedCorrelation
/-! An actual [0,1] Brownian compact-end read is the complete missing
low-frequency part of the Kac white-noise integral after shifting time
by log a. This is a joint Gaussian identity, not a variance comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology ProbabilityTheory
def lowGain (t:ℝ):ℝ:=sqrt 2*exp (-t/2)
def lowUnit (F:FBM (1/2))(t:ℝ)(z:F.Ω):ℝ:=
  lowGain t*unitRightRead F (show (0:ℝ)≤1 by norm_num) 1 (false,exp (-t)) z
theorem low_unit_gram (F:FBM (1/2))(s t:ℝ):
    cov[lowUnit F s,lowUnit F t;F.μ]=windowKernel 0 1 s t:=by
  change cov[(fun z=>lowGain s*unitRightRead F (show (0:ℝ)≤1 by norm_num) 1 (false,exp (-s)) z),
    (fun z=>lowGain t*unitRightRead F (show (0:ℝ)≤1 by norm_num) 1 (false,exp (-t)) z);F.μ]=_
  rw [covariance_const_mul_left,covariance_const_mul_right,unitRightRead_cov F (show (0:ℝ)<1 by norm_num)]
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply Eq.trans (b:=∫y in (0:ℝ)..1,pulse s y*pulse t y)
  · apply intervalIntegral.integral_congr
    intro y _
    simp only [pulse,lowGain,rightWeight,rightOffset,rightSlope,Bool.false_eq_true,ite_false,zero_add,div_one]
    ring
  · exact window_gram s t 0 1

theorem low_unit_gaussian (F:FBM (1/2)):IsGaussianProcess (lowUnit F) F.μ:=
  ((smoothBrown_gaussian F (show (0:ℝ)≤1 by norm_num)).comp_right (fun t:ℝ=>rightLoad false (exp (-t)) 1 1)).smul lowGain
theorem low_unit_centered (F:FBM (1/2))(t:ℝ):(∫z,lowUnit F t z ∂F.μ)=0:=by
  simp only [lowUnit,unitRightRead,integral_const_mul,smoothBrown_centered F (show (0:ℝ)<1 by norm_num),mul_zero]
theorem low_unit_meas (F:FBM (1/2))(t:ℝ):Measurable (lowUnit F t):=
  measurable_const.mul (smoothBrown_meas F (show (0:ℝ)≤1 by norm_num) _)
theorem low_kernel_clock {a:ℝ}(a0:0<a)(s t:ℝ):
    windowKernel 0 1 (s-log a) (t-log a)=windowKernel 0 a s t:=by
  have E(x:ℝ):exp (-(x-log a))=exp (-x)*a:=by rw [show -(x-log a)= -x+log a by ring,exp_add,exp_log a0]
  have D:decay (s-log a) (t-log a)=decay s t*a:=by simp only [decay,E];ring
  have S:stationary (s-log a) (t-log a)=stationary s t:=by unfold stationary;rw [show s-log a-(t-log a)=s-t by ring]
  simp only [windowKernel,S,mul_zero,exp_zero,mul_one,D,neg_mul]
#print axioms low_unit_gram
#print axioms low_kernel_clock
end KiwiLean.R033
