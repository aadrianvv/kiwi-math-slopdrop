import KiwiLean.R033.PhysicalSmoothWindow
/-! Exact future-pulse identification on each original physical Brownian
sample. A single uniform negative compact right cap controls arbitrarily
far future times, not just another compact interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory

theorem smoothBrown_rescale_weight (F:FBM (1/2)){a b c:ℝ}(ab:a<b)(g h:SmoothWeight)
    (w:∀y,g.w y=c*h.w y)(d:∀y,g.d y=c*h.d y)(z:F.Ω):
    smoothBrown F ab.le g z=c*smoothBrown F ab.le h z:=by
  simp only [smoothBrown_physical F ab,endpointIntegral,w,d,mul_assoc c,intervalIntegral.integral_const_mul,mul_sub]

theorem actual_read_rescale_weight {Y:Type*}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω)
    (c:ℝ)(g h:SmoothWeight)(w:∀y,g.w y=c*h.w y)(d:∀y,g.d y=c*h.d y)(z:Y):
    smoothActualRead F H e g z=c*smoothActualRead F H e h z:=by
  unfold smoothActualRead smoothWorldRead
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>smoothBrown_rescale_weight F (dyadOld_lt H i) g h w d _)

theorem actual_future_right_read {Y:Type*}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω)(t J:ℝ)(z:Y):
    let R:ℝ:=(H:ℝ)+2
    let w:=R*exp (-t)
    smoothActualRead F H e (pulseLoad t) z=
       (sqrt 2*exp (-t/2))*smoothActualRead F H e (rightLoad false w R J) z:=by
  let R:ℝ:=(H:ℝ)+2
  have r0:0<R:=by dsimp only [R];positivity
  have q:R*exp (-t)/R=exp (-t):=by field_simp [r0.ne']
  have W(y:ℝ):rightWeight false (R*exp (-t)) R J y=exp (-exp (-t)*y):=by
    simp only [rightWeight,rightSlope,rightOffset,Bool.false_eq_true,ite_false,zero_add,q]
  apply actual_read_rescale_weight
  · intro y
    change pulse t y=_*rightWeight false (R*exp (-t)) R J y
    rw [W];rfl
  · intro y
    change (-exp (-t))*pulse t y=_*(rightSlope false (R*exp (-t)) R*rightWeight false (R*exp (-t)) R J y)
    simp only [pulse,W,rightSlope,Bool.false_eq_true,ite_false,q]
    ring

theorem normalized_future_clock {R:ℝ}(r0:0≤R)(t:ℝ):
    (sqrt 2*exp (-t/2))*sqrt R=sqrt (2*(R*exp (-t))):=by
  rw [sqrt_mul (by norm_num:0≤(2:ℝ)),sqrt_mul r0,exp_half];ring

#print axioms actual_future_right_read
end KiwiLean.R033
