import KiwiLean.R404.Dec23SignedSnapshotCutoff
import KiwiLean.R404.Dec23SignedCriticalWildcardPriors
/-! Critical-plus-signed physical law is reduced to fixed, strictly positive,
dyadic or otherwise cofinally chosen importance apertures. No continuum
near-critical state or full trajectory is given. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric MeasureTheory GPSMarks GPSLocal ArmMenger
open scoped ENNReal Topology

def initialSnapshot (R:ℝ)(m:Marks):State:=encode (snapshotScale R) (snapshotScale_pos R) (splitField m).1
theorem initialSnapshot_measurable (R:ℝ):Measurable (initialSnapshot R):=
  (continuous_encode _ _).measurable.comp (measurable_fst.comp physical_split_field.measurable)

def cutJointLaw (t e R:ℝ)(shift:ℝ→ℂ):ProbabilityMeasure (State×State):=
  markProbability.map (fun m=>(initialSnapshot R m,snapshotCut t e R shift m))
def trueJointLaw (t R:ℝ):ProbabilityMeasure (State×State):=
  markProbability.map (fun m=>(initialSnapshot R m,snapshotFull t R m))

theorem signed_joint_limit_of_fixed_cutoffs {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (papers:CriticalPaperLimits D){t:ℝ}(sign:t=1 ∨ t= -1)(shift:ℝ→ℂ)
    (drift:∀e>0,‖shift e‖≤e/128)
    (fixed:∃ᶠ e in 𝓝[>] (0:ℝ),∃w:ProbabilityMeasure (State×State),
      Tendsto (fun R:ℝ=>cutJointLaw t e R shift) atTop (𝓝 w)):
    ∃v:ProbabilityMeasure (State×State),Tendsto (trueJointLaw t) atTop (𝓝 v):=by
  obtain ⟨N,mixed⟩:=unmarked_mixed_four_from_critical_papers papers
  apply GPSCutoff.exists_weak_limit_of_coupled_cutoffs
  intro δ dp
  obtain ⟨e,⟨w,lim⟩,close⟩:=(fixed.and_eventually (snapshot_joint_cutoff initialSnapshot
    initialSnapshot_measurable disks mixed sign shift drift dp)).exists
  exact ⟨fun R=>cutJointLaw t e R shift,w,lim,close⟩

theorem fixed_cutoffs_give_signed_marginal {t:ℝ}(sign:t=1 ∨ t= -1)
    {v:ProbabilityMeasure (State×State)}(joint:Tendsto (trueJointLaw t) atTop (𝓝 v)):
    Tendsto (signedMeshStateLaw t) atTop (𝓝 (v.map Prod.snd)):=by
  have C:Continuous (fun w:ProbabilityMeasure (State×State)=>w.map Prod.snd):=
    ProbabilityMeasure.continuous_map continuous_snd
  apply (C.continuousAt.tendsto.comp joint).congr'
  filter_upwards [snapshot_full_law sign] with R hl
  change (trueJointLaw t R).map Prod.snd=signedMeshStateLaw t R
  rw [←hl]
  apply Subtype.ext
  change (markLaw.map (fun m=>(initialSnapshot R m,snapshotFull t R m))).map Prod.snd=_
  rw [Measure.map_map measurable_snd ((initialSnapshot_measurable R).prodMk (measurable_snapshotFull t R))]
  rfl

#print axioms signed_joint_limit_of_fixed_cutoffs
#print axioms fixed_cutoffs_give_signed_marginal
end KiwiLean.R404.Triangular.GPSPlane