import KiwiLean.R404.Dec23PlanePhysicalPorts
import KiwiLean.R404.Dec23PlaneWeakLaw
import KiwiLean.R404.Dec23RectFromUniformFour
import KiwiLean.R404.TriangularShortcutSixLocalExt
import KiwiLean.R404.TriangularRectRSWMacroArm

/-! No signed microscopic correlation input. The external macroscopic
input is the ordinary weak one-time physical quad law; the other
nonlocal ingredient is explicit planar arc straightening. All
nearcritical arm, strip, blocking and arm-ratio estimates are derived
from ordinary *critical* paper powers and the critical disk amplitude. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Real Metric MeasureTheory RecordCross ArmMenger PhysicalArm Pivotal RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

private theorem close_between {p u:Icc (0:ℝ) 1}(h:(u:ℝ)∈betweenCritical p):
    |(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|:=by
  have hp:(u:ℝ)∈paramSpan p:=by
    simpa only [paramSpan,betweenCritical,show (critical:ℝ)=1/2 from rfl,min_comm (p:ℝ),max_comm (p:ℝ)] using h
  exact closer ⟨hp.1.le,hp.2.le⟩

theorem plane_macro_inputs {ι σ State:Type*} [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)(law:ℝ→ProbabilityMeasure State)
    (clock:ℝ→ℝ)(gps:GPSWeakStateLimitInput E law clock){c₄ c:ℝ}
    (cal:Tendsto (fun r:ℝ=>clock r*r^(5/4:ℝ)) atTop (𝓝 c₄))(arc:ShortcutArcStraightening PhysicalPlane)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {z:ι→PhysicalPlane}{o:ι}{lam:ℝ}(f:σ→NearCriticalMultipointPath z o lam):
    Nonempty (ShortcutWeakMacroInputs D (law (2*c₄*lam)) f):=by
  have band:∀ᶠ r:ℝ in atTop,c/2≤r^armExponent*diskProb r ∧ r^armExponent*diskProb r≤c+1:=by
    exact (disk.eventually (Ioo_mem_nhds (half_lt_self hc) (by linarith:c<c+1))).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have all:=physical_four_six_together paper (half_pos hc) band
  obtain ⟨K,K1,uni⟩:=all.1 (|lam|+1) (by positivity)
  have env:=critical_envelope_from_two_sided_order (half_pos hc) band
  obtain ⟨A,A1,G⟩:=uniform_full_rect_arms_from_limit hc disk env (by positivity:0≤|lam|+1) K1 uni
  have rtest (j:σ):∀ᶠ R:ℝ in atTop,∀u:Icc (0:ℝ) 1,(u:ℝ)∈betweenCritical ((f j).p R) ∪ betweenCritical (unitInterval.symm ((f j).p R))→RectArmPower u ⌊1*R⌋₊ A:=by
    filter_upwards [G,path_window (f j)] with R tests near u hu
    rw [one_mul]
    apply tests
    rcases hu with hu|hu
    · exact (close_between hu).trans near
    exact (close_between hu).trans ((reflected_radius _).le.trans near)
  obtain ⟨d,C,β,dp,d1,C0,βp,tests⟩:=all.2 (|lam|+1) (by positivity)
  have sixp:MultipointShortcutSixPower f:=by
    apply MultipointShortcutSixPower.of_local_window
    intro j
    refine ⟨d,C,β,dp,d1,C0,βp,?_⟩
    filter_upwards [tests,path_window (f j)] with R H near
    exact H ((f j).p R) near
  have unit:=sixp.shortcutUnitOrdinary (fun j=>blocking_of_rect_arms (f j).p (by positivity : 0≤|lam|+1) A1 (show (0:ℝ)<1 by norm_num) (path_window (f j)) (rtest j))
  have lower:=annulusLower_of_rect_arms f (show (0:ℝ)<1 by norm_num) A1 (fun j=>(rtest j).mono (fun R H u hu=>H u (Or.inl hu)))
  exact ShortcutWeakMacroInputs.nonemptyOfGPSWeakStateLimit E law clock gps f cal arc unit
    ⟨1,by norm_num,fun j i a b ap ab b1=>lower j i a b ap ab b1.le⟩

#print axioms plane_macro_inputs
end KiwiLean.R404.Triangular.PlaneFusion
