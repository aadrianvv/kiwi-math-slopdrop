import KiwiLean.R033.SmoothBrownianGram
import KiwiLean.R033.RightSmoothLoad
import KiwiLean.R033.ClippedReferenceValue
import KiwiLean.R033.RightSignBlock
/-! Genuine joint observation of the original Kac right-frequency read and
the reference exponential pulse of the SAME Brownian increment, including
reflected positive weights. They are not independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory

def pulseLoad (t:ℝ):SmoothWeight:=
  ⟨pulse t,fun y=>(-exp (-t))*pulse t y,continuous_const.mul (pulse_y_cont t),by
    intro y
    convert! (((hasDerivAt_id y).const_mul (-exp (-t))).exp.const_mul (sqrt 2*exp (-t/2))) using 1
    unfold pulse;dsimp only [id_eq];ring⟩

theorem pulseLoad_read (F:FBM (1/2)){a b:ℝ}(ab:a<b)(t:ℝ):
    smoothBrown F ab.le (pulseLoad t)=brownianPulse F ab.le t:=by
  funext z
  rw [smoothBrown_physical F ab,brownianPulse_physical F ab]
  unfold endpointIntegral primitiveOutput
  change _-(∫y in a..b,((-exp (-t))*pulse t y)*F.B (y-a) z)=_
  simp_rw [mul_assoc (-exp (-t))]
  rw [intervalIntegral.integral_const_mul]
  change pulse t b*F.B (b-a) z-_=_
  ring

theorem rightLoad_read (F:FBM (1/2)){a b:ℝ}(ab:a<b)(rev:Bool)(w R J:ℝ):
    smoothBrown F ab.le (rightLoad rev w R J)=(fun z=>rightBrown F z rev w R J a b):=by
  funext z
  exact smoothBrown_physical F ab _ z

theorem right_ref_positive_corr (F:FBM (1/2)){a b:ℝ}(ab:a<b)(t:ℝ)(rev:Bool)(w R J:ℝ):
    0≤cov[brownianPulse F ab.le t,(fun z=>rightBrown F z rev w R J a b);F.μ]:=by
  rw [←pulseLoad_read F ab,←rightLoad_read F ab]
  exact smoothBrown_nonnegative_covariance F ab _ _ (fun y _=>pulse_nonneg t y) (fun y _=>(exp_pos _).le)

#print axioms right_ref_positive_corr
end KiwiLean.R033
