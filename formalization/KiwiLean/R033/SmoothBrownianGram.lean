import KiwiLean.R033.SmoothPathRead
import KiwiLean.R033.BrownianCovariance
/-! Full covariance of original and reflected right-end reads with all the
stationary reference constraints. It is the usual positive-kernel Gram
integral, on the very continuous Brownian sample used in the coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

theorem smoothBrown_weighted (F:FBM (1/2)){a b:ℝ}(ab:a<b){Y:F.Ω→ℝ}
    (hY:MemLp Y 2 F.μ)(g:SmoothWeight):
    (∫ω,Y ω*smoothBrown F ab.le g ω ∂F.μ)=endpointIntegral a b g.w g.d (fun y=>∫ω,Y ω*F.B (y-a) ω ∂F.μ):=by
  let Z:=fun ω=>Y ω • F.block (b-a) ω
  have hi:Integrable Z F.μ:=memLp_one_iff_integrable.mp (hY.smul (F.block_law _).memLp_two)
  have he(ω:F.Ω):Y ω*smoothBrown F ab.le g ω=smoothBlock ab.le g (Z ω):=(map_smul (smoothBlock ab.le g) (Y ω) (F.block (b-a) ω)).symm
  simp_rw [he]
  rw [(smoothBlock ab.le g).integral_comp_comm hi]
  change endpointIntegral a b g.w g.d (readPath a b (∫ω,Z ω ∂F.μ))=_
  apply endpoint_function_congr ab.le
  intro y hy
  unfold readPath
  rw [ContinuousMap.integral_apply hi]
  apply integral_congr_ae;filter_upwards with ω
  change Y ω*F.block (b-a) ω (rescale (b-a) (y-a))=_
  rw [F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a)]
theorem smoothBrown_centered (F:FBM (1/2)){a b:ℝ}(ab:a<b)(g:SmoothWeight):
    (∫ω,smoothBrown F ab.le g ω ∂F.μ)=0:=by
  have H:=smoothBrown_weighted F ab (Y:=fun _=>1) (memLp_const (1:ℝ)) g
  simpa only [one_mul,F.centered,endpointIntegral,mul_zero,intervalIntegral.integral_zero,sub_zero] using H

theorem smoothBrown_pair (F:FBM (1/2)){a b z:ℝ}(ab:a<b)(az:a≤z)(zb:z≤b)(g:SmoothWeight):
    (∫ω,F.B (z-a) ω*smoothBrown F ab.le g ω ∂F.μ)=∫y in a..z,g.w y:=by
  rw [smoothBrown_weighted F ab (F.gaussian.hasGaussianLaw_eval _).memLp_two]
  exact (endpoint_function_congr ab.le g.w g.d (fun y hy=>brownian_mixed_min F hy.1 az)).trans (endpoint_function_min az zb g.cd g.fd)
theorem smoothBrown_covariance (F:FBM (1/2)){a b:ℝ}(ab:a<b)(g h:SmoothWeight):
    cov[smoothBrown F ab.le g,smoothBrown F ab.le h;F.μ]=∫y in a..b,h.w y*g.w y:=by
  rw [covariance_eq_sub ((smoothBrown_gaussian F ab.le).hasGaussianLaw_eval g).memLp_two
          ((smoothBrown_gaussian F ab.le).hasGaussianLaw_eval h).memLp_two,
      smoothBrown_centered F ab g,smoothBrown_centered F ab h,mul_zero,sub_zero]
  change (∫ x,smoothBrown F ab.le g x*smoothBrown F ab.le h x ∂F.μ)=_
  rw [smoothBrown_weighted F ab ((smoothBrown_gaussian F ab.le).hasGaussianLaw_eval g).memLp_two]
  have cg:Continuous g.w:=continuous_iff_continuousAt.mpr fun y=>(g.fd y).continuousAt
  apply (endpoint_function_congr ab.le h.w h.d (V:=fun y=>∫z in a..y,g.w z) _).trans (endpoint_function_twice a b h.cd h.fd cg)
  intro y hy
  simp_rw [mul_comm (smoothBrown F ab.le g _) (F.B (y-a) _)]
  exact smoothBrown_pair F ab hy.1 hy.2 g

theorem smoothBrown_nonnegative_covariance (F:FBM (1/2)){a b:ℝ}(ab:a<b)(g h:SmoothWeight)
    (hg:∀y∈Icc a b,0≤g.w y)(hh:∀y∈Icc a b,0≤h.w y):
    0≤cov[smoothBrown F ab.le g,smoothBrown F ab.le h;F.μ]:=by
  rw [smoothBrown_covariance F ab]
  exact intervalIntegral.integral_nonneg ab.le (fun y hy=>mul_nonneg (hh y hy) (hg y hy))
#print axioms smoothBrown_covariance
#print axioms smoothBrown_nonnegative_covariance
end KiwiLean.R033