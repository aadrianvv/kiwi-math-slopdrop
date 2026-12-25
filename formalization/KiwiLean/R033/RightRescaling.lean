import KiwiLean.R033.PhysicalRightFrequency
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Exact change of physical units for original and reflected exponential
Kac right-end kernels, including w=0 and the actual odd/even cutoff offset. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real MeasureTheory
theorem right_weight_rescale {R:ℝ}(r0:0<R)(rev:Bool)(w J v:ℝ):
    rightWeight rev w R J (R*v)=rightWeight rev w 1 (J/R) v:=by
  unfold rightWeight;congr 1
  cases rev <;>simp only [rightOffset,rightSlope,Bool.false_eq_true,ite_true,ite_false,div_one,zero_add] <;> field_simp [r0.ne']
theorem two_right_gram_rescale {R:ℝ}(r0:0<R)(J w u:ℝ)(s t:Bool):
    R⁻¹*(∫y in 2..R,rightWeight t u R J y*rightWeight s w R J y)=
    ∫v in (2/R)..1,rightWeight t u 1 (J/R) v*rightWeight s w 1 (J/R) v:=by
  let f:=fun y=>rightWeight t u R J y*rightWeight s w R J y
  have H:=intervalIntegral.integral_comp_mul_left (a:=2/R) (b:=1) f r0.ne'
  rw [smul_eq_mul,show R*(2/R)=2 by field_simp [r0.ne'],mul_one] at H
  exact H.symm.trans (intervalIntegral.integral_congr (fun z _=>by simp only [f,right_weight_rescale r0]))
#print axioms two_right_gram_rescale
end KiwiLean.R033
