import KiwiLean.R404.Dec23TwoTimeColourLimit
import KiwiLean.R404.Dec23TwoBiasReversal
import KiwiLean.R404.Dec23OppositeSnapshot
/-! Genuine common-label joint reversal at the critical and signed
fixed snapshots. The same marked configuration determines both heads.
A weak joint negative input yields the full joint critical/positive
limit; there is no independence hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory GPSMarks KiwiLean.R398.Arm
open scoped ENNReal Topology
local instance stateSecondCountable : SecondCountableTopology State := (GPSQuad.quad_state_compact_metric (X:=Plane)).2.2
def coupledBias (p q:Bias):ProbabilityMeasure (Config×Config):=
  ProbabilityMeasure.map (⟨markLaw,inferInstance⟩:ProbabilityMeasure Marks) (pairFlags p q)
def signedJointMesh (R:ℝ)(rp:0<R)(p q:Bias):ProbabilityMeasure (State×State):=(coupledBias p q).map (twoHeads R rp)
theorem two_bias_states (R:ℝ)(rp:0<R)(p q:Bias):
    (coupledBias p q).map (twoTails R rp)=signedJointMesh R rp (unitInterval.symm p) (unitInterval.symm q):=by
  apply Subtype.ext
  change (markLaw.map (pairFlags p q)).map (twoTails R rp)=(markLaw.map (pairFlags (unitInterval.symm p) (unitInterval.symm q))).map (twoHeads R rp)
  have h:Measurable (twoHeads R rp):=((continuous_encode _ _).measurable.comp measurable_fst).prodMk ((continuous_encode _ _).measurable.comp measurable_snd)
  rw [←two_bias_reversal,Measure.map_map h measurable_reversedFlags]
  rfl
theorem critical_opposite_joint {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    (R:ι→ℝ)(rp:∀i,0<R i)(big:Tendsto R l atTop)(t:ℝ)(m:ProbabilityMeasure (State×State))
    (one:Tendsto (fun i=>signedJointMesh (R i) (rp i) critical (nearCriticalProbability t (R i))) l (𝓝 m)):
    Tendsto (fun i=>signedJointMesh (R i) (rp i) critical (nearCriticalProbability (-t) (R i))) l (𝓝 (m.map twoMates)):=by
  have H:=physical_two_time_flip R rp big (fun i=>coupledBias critical (nearCriticalProbability t (R i))) m one
  have fix:unitInterval.symm critical=critical:=by apply Subtype.ext;norm_num [unitInterval.symm,critical]
  apply H.congr'
  filter_upwards [big.eventually (physical_bias_reversal t)] with i hi
  rw [two_bias_states,fix,hi]
#print axioms two_bias_states
#print axioms critical_opposite_joint
end KiwiLean.R404.Triangular.GPSPlane