import KiwiLean.R404.Dec23IntegerDiskTrajectory
import KiwiLean.R404.Dec23TwoMeshDilation
/-! Read the *joint true critical/tilted ordinary quad states* under
the ranked linear tilt from an INTEGER-only unmarked Euclidean-clock
path theorem and a single critical disk amplitude. The point process,
pivotal law, continuum volume, and Yao-square conventions are absent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real MeasureTheory Metric GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
local instance intStateSecondCountable : SecondCountableTopology State:=(GPSQuad.quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
def setPair (p q:Bias)(m:Marks):Config×Config:=(configuration p m,configuration q m)
theorem measurable_setPair (p q:Bias):Measurable (setPair p q):=
  (measurePreserving_configuration p).measurable.prodMk (measurePreserving_configuration q).measurable
def markPair (p q:Bias):ProbabilityMeasure (Config×Config):=originalMarks.map (setPair p q)
def pairOfStates (R:ℝ)(rp:0<R)(p q:Bias):ProbabilityMeasure (State×State):=(markPair p q).map (encodeTwo R rp)
variable {a:ℕ→ℝ}{T:Type*}[PseudoMetricSpace T][MeasurableSpace T][OpensMeasurableSpace T]

theorem mesh_pair_read (J:IntegerPathPrior a T)(R:ℝ)(p q:Bias)(nz:a (integerRadius R)≠0):
    (J.rounded R).map (fun x=>(J.eval x (linearTime a p (integerRadius R)),J.eval x (linearTime a q (integerRadius R))))=
      pairOfStates (integerRadius R) (integerRadius_pos R) p q:=by
  apply Subtype.ext
  let s:=linearTime a p (integerRadius R)
  let t:=linearTime a q (integerRadius R)
  have readMeas:Measurable (fun x=>(J.eval x s,J.eval x t)):=(J.eval_measurable s).prodMk (J.eval_measurable t)
  change (markLaw.map (J.sample ⌊R⌋₊)).map (fun x=>(J.eval x s,J.eval x t))=(markLaw.map (setPair p q)).map (encodeTwo _ _)
  rw [Measure.map_map readMeas (J.sample_measurable _),Measure.map_map (continuous_encodeTwo _ _).measurable (measurable_setPair p q)]
  apply Measure.map_congr
  have sp:atClock a (⌊R⌋₊+1) s=p:=atClock_inverse a (integerRadius_pos R) nz p
  have tq:atClock a (⌊R⌋₊+1) t=q:=atClock_inverse a (integerRadius_pos R) nz q
  filter_upwards [J.literal ⌊R⌋₊ s,J.literal ⌊R⌋₊ t] with m first last
  rw [sp] at first
  rw [tq] at last
  exact Prod.ext first last

def IntegerPathPrior.jointLaw (J:IntegerPathPrior a T)(t:ℝ):ProbabilityMeasure (State×State):=
  J.limit.map (fun x=>(J.eval x 0,J.eval x t))

theorem integer_signed_pair (J:IntegerPathPrior a T){d:ℝ}(dp:0<d)
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))(t:ℝ)
    (R:ℕ→ℝ)(rp:∀i,0<R i)(big:Tendsto R atTop atTop):
    Tendsto (fun i=>pairOfStates (integerRadius (R i)) (integerRadius_pos (R i)) critical (nearCriticalProbability t (R i))) atTop (𝓝 (J.jointLaw (t*d))):=by
  have pos:=positive_of_sharp dp sharp
  let raw:=J.asCofinal pos
  have atZero (i:ℕ):linearTime a critical (integerRadius (R i))=0:=by simp [linearTime,critical]
  have zero:Tendsto (fun i=>linearTime a critical (integerRadius (R i))) atTop (𝓝 0):=tendsto_const_nhds.congr (fun i=>(atZero i).symm)
  have H:=raw.ordinary_joint_times R rp big zero ((disk_time sharp t).comp big)
  apply H.congr'
  filter_upwards [(integerRadius_diverges.comp big).eventually pos] with i hi
  exact mesh_pair_read J _ _ _ hi.ne'

theorem real_signed_pair (J:IntegerPathPrior a T){d:ℝ}(dp:0<d)
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))(t:ℝ)
    (R:ℕ→ℝ)(rp:∀i,0<R i)(big:Tendsto R atTop atTop):
    Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 (J.jointLaw (t*d))):=by
  let cs:=fun i:ℕ=>(⟨(integerRadius (R i):ℝ)/R i,div_pos (integerRadius_pos _) (rp i)⟩:Factor)
  have sc:Tendsto cs atTop (𝓝 ⟨1,zero_lt_one⟩):=tendsto_subtype_rng.mpr (integerRadius_ratio.comp big)
  apply rounding_two_observations R rp cs sc (fun i=>markPair critical (nearCriticalProbability t (R i)))
  apply (integer_signed_pair J dp sharp t R rp big).congr
  intro i
  have sz:(cs i).val*R i=integerRadius (R i):=div_mul_cancel₀ _ (rp i).ne'
  let law:=markPair critical (nearCriticalProbability t (R i))
  have same {u v:ℝ}(eq:u=v)(hu:0<u)(hv:0<v):law.map (encodeTwo u hu)=law.map (encodeTwo v hv):=by cases eq;rfl
  exact same sz.symm _ _

theorem critical_signed_states_from_euclidean_ensemble {U:ℝ→Set Site}{C d:ℝ}
    (J:IntegerPathPrior (fun n=>Clock.weight (Clock.diskExit n)) T)(ds:Clock.DiskInput U C d)(t:ℝ)
    (R:ℕ→ℝ)(rp:∀i,0<R i)(big:Tendsto R atTop atTop):
    Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 (J.jointLaw (t*d))):=
  real_signed_pair J ds.positive (ds.center.comp tendsto_natCast_atTop_atTop) t R rp big
/-- The denominator may instead use the paper's stated bounded-width rim
mask itself. No equality of finite-mesh disk/face/square events is asserted. -/
theorem critical_signed_states_at_disk_mask {U:ℝ→Set Site}{C d:ℝ}
    (J:IntegerPathPrior (fun n=>Clock.weight (U n)) T)(ds:Clock.DiskInput U C d)(t:ℝ)
    (R:ℕ→ℝ)(rp:∀i,0<R i)(big:Tendsto R atTop atTop):
    Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 (J.jointLaw (t*d))):=
  real_signed_pair J ds.positive (ds.asymptotic.comp tendsto_natCast_atTop_atTop) t R rp big
#print axioms critical_signed_states_at_disk_mask
#print axioms mesh_pair_read
#print axioms real_signed_pair
#print axioms critical_signed_states_from_euclidean_ensemble
end KiwiLean.R404.Triangular.DiskThreshold