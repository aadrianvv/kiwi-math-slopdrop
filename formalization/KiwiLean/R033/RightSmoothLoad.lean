import KiwiLean.R033.PhysicalRightFrequency
import KiwiLean.R033.SmoothBrownianGram
/-! Opposite and direct compact-end kernels are smooth in the physical
noise coordinate, and share a strictly positive Gram lower bound uniform
over all compact frequencies including zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology

def rightLoad (rev:Bool)(w R J:ℝ):SmoothWeight:=
  ⟨rightWeight rev w R J,fun y=>rightSlope rev w R*rightWeight rev w R J y,
    by unfold rightWeight;fun_prop,rightWeight_deriv rev w R J⟩

theorem unit_right_bounds {K w J a y:ℝ}(wa:0≤w)(wk:w≤K)(j1:1≤J)(j3:J≤3)
    (a0:0≤a)(ay:y∈Icc a 1)(rev:Bool):
    exp (-3*K)≤rightWeight rev w 1 J y ∧ rightWeight rev w 1 J y≤1:=by
  refine ⟨?_,rightWeight_le_one a0 j1 wa (by norm_num) rev ay⟩
  apply exp_le_exp.mpr
  have y0:=a0.trans ay.1
  cases rev <;>simp only [rightOffset,rightSlope,Bool.false_eq_true,ite_false,ite_true,zero_add,div_one]
  · nlinarith only [mul_nonneg wa (sub_nonneg.mpr ay.2),wk,wa]
  · nlinarith only [mul_nonneg wa y0,mul_nonneg wa (sub_nonneg.mpr j3),wk]

theorem unit_right_gram {K J a w v:ℝ}(ha:0≤a)(a2:a≤1/2)(j1:1≤J)(j3:J≤3)
    (hw:w∈Icc 0 K)(hv:v∈Icc 0 K)(s t:Bool):
    let f:=rightWeight s w 1 J
    let g:=rightWeight t v 1 J
    (exp (-3*K))^2/2≤(∫y in a..1,g y*f y) ∧ (∫y in a..1,g y*f y)≤1:=by
  let f:=rightWeight s w 1 J
  let g:=rightWeight t v 1 J
  have ab:a≤1:=by linarith only [a2]
  have c:Continuous (fun y=>g y*f y):=by unfold f g rightWeight;fun_prop
  have el:=(exp_pos (-3*K)).le
  have l(y:ℝ)(hy:y∈Icc a 1):exp (-3*K)^2≤g y*f y:=by
    obtain ⟨lw,_⟩:=unit_right_bounds hw.1 hw.2 j1 j3 ha hy s
    obtain ⟨lv,_⟩:=unit_right_bounds hv.1 hv.2 j1 j3 ha hy t
    rw [sq];exact mul_le_mul lv lw el (exp_pos _).le
  have u(y:ℝ)(hy:y∈Icc a 1):g y*f y≤1:=by
    exact (mul_le_mul (unit_right_bounds hv.1 hv.2 j1 j3 ha hy t).2 (unit_right_bounds hw.1 hw.2 j1 j3 ha hy s).2 (exp_pos _).le zero_le_one).trans_eq (one_mul _)
  have A:=intervalIntegral.integral_mono_on (μ:=volume) ab (intervalIntegrable_const (c:=exp (-3*K)^2)) (c.intervalIntegrable _ _) l
  have B:=intervalIntegral.integral_mono_on (μ:=volume) ab (c.intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ))) u
  rw [intervalIntegral.integral_const,smul_eq_mul] at A B
  exact ⟨le_trans (by nlinarith only [mul_nonneg (sq_nonneg (exp (-3*K))) (sub_nonneg.mpr a2)]) A,le_trans B (by linarith only [ha])⟩

def unitRightRead (F:FBM (1/2)){a:ℝ}(ab:a≤1)(J:ℝ)(sw:Bool×ℝ):F.Ω→ℝ:=
  smoothBrown F ab (rightLoad sw.1 sw.2 1 J)
theorem unitRightRead_cov (F:FBM (1/2)){a J:ℝ}(ab:a<1)(i j:Bool×ℝ):
    cov[unitRightRead F ab.le J i,unitRightRead F ab.le J j;F.μ]=
      ∫y in a..1,rightWeight j.1 j.2 1 J y*rightWeight i.1 i.2 1 J y:=
  smoothBrown_covariance F ab _ _
#print axioms unit_right_gram
#print axioms unitRightRead_cov
end KiwiLean.R033
