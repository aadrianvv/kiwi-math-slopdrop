import KiwiLean.R033.EndpointStieltjes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Pairing an arbitrary smooth physical weight with the min kernel on an
interval. Right-facing and reflected weights may be combined; neither
monotonicity nor a strictly positive frequency is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real

theorem endpoint_function_congr {a b:ℝ} (ab:a≤b) (f df:ℝ→ℝ) {W V:ℝ→ℝ}
    (eq:∀y∈Icc a b,W y=V y):endpointIntegral a b f df W=endpointIntegral a b f df V:=by
  have E:(∫y in a..b,df y*W y)=∫y in a..b,df y*V y:=by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le ab] at hy
    change df y*W y=df y*V y
    rw [eq y hy]
  simp only [endpointIntegral,E,eq _ ⟨ab,le_rfl⟩]

theorem endpoint_function_ftc (a b:ℝ) {f df W dW:ℝ→ℝ}
    (cf:Continuous df)(fd:∀y,HasDerivAt f (df y) y)
    (cw:Continuous dW)(wd:∀y,HasDerivAt W (dW y) y):
    endpointIntegral a b f df W=f a*W a+∫y in a..b,f y*dW y:=by
  have f':Continuous f:=continuous_iff_continuousAt.mpr fun y=>(fd y).continuousAt
  have w':Continuous W:=continuous_iff_continuousAt.mpr fun y=>(wd y).continuousAt
  have E:=intervalIntegral.integral_deriv_mul_eq_sub (a:=a) (b:=b) (fun y _=>fd y) (fun y _=>wd y)
    (cf.intervalIntegrable a b) (cw.intervalIntegrable a b)
  rw [intervalIntegral.integral_add (f:=fun y=>df y*W y) (g:=fun y=>f y*dW y)
    ((cf.mul w').intervalIntegrable _ _) ((f'.mul cw).intervalIntegrable _ _)] at E
  unfold endpointIntegral;linarith only [E]

theorem endpoint_function_min {a b z:ℝ}(az:a≤z)(zb:z≤b){f df:ℝ→ℝ}
    (cf:Continuous df)(fd:∀y,HasDerivAt f (df y) y):
    endpointIntegral a b f df (fun y=>min y z-a)=∫y in a..z,f y:=by
  let g:=fun y:ℝ=>df y*(min y z-a)
  have cg:Continuous g:=cf.mul ((continuous_id.min continuous_const).sub continuous_const)
  have left:(∫y in a..z,g y)=∫y in a..z,df y*(y-a):=by
    apply intervalIntegral.integral_congr;intro y hy;rw [uIcc_of_le az] at hy;simp [g,min_eq_left hy.2]
  have right:(∫y in z..b,g y)=(∫y in z..b,df y)*(z-a):=by
    rw [←intervalIntegral.integral_mul_const];apply intervalIntegral.integral_congr
    intro y hy;rw [uIcc_of_le zb] at hy;simp [g,min_eq_right hy.1]
  have E:=endpoint_function_ftc a z cf fd (show Continuous (fun _:ℝ=>1) from continuous_const)
    (fun y=>(hasDerivAt_id y).sub_const a)
  simp only [endpointIntegral,id_eq,sub_self,mul_zero,zero_add,mul_one] at E
  have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y (_:y∈uIcc z b)=>fd y) (cf.intervalIntegrable z b)
  change f b*(min b z-a)-(∫y in a..b,g y)=_
  rw [min_eq_right zb,←intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable a z) (cg.intervalIntegrable z b),left,right,D]
  linarith only [E]

theorem endpoint_function_twice (a b:ℝ){f df g:ℝ→ℝ}
    (cf:Continuous df)(fd:∀y,HasDerivAt f (df y) y)(cg:Continuous g):
    endpointIntegral a b f df (fun z=>∫y in a..z,g y)=∫y in a..b,f y*g y:=by
  have X:=endpoint_function_ftc a b cf fd cg (fun z=>intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a z)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt)
  simpa only [intervalIntegral.integral_same,mul_zero,zero_add] using X
#print axioms endpoint_function_min
#print axioms endpoint_function_twice
end KiwiLean.R033