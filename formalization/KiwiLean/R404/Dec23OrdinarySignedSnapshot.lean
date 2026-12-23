import KiwiLean.R404.Dec23PlaneSnapshotInput
import KiwiLean.R404.Dec23PlaneDiskCauchy
import KiwiLean.R404.Dec23LiteralSignedSamples
import KiwiLean.R404.Dec23ReferenceSamples
/-! Reduction to an ORDINARY single-color, single fixed signed state
of unconditioned triangular-lattice percolation. No continuity of a
time parameter, clock conversion, marked trajectory or continuum joint
area is in the input. All moving parameters are handled separately by
the true physical conditional/circuit and periodic Russo estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function PlaneFusion ArmMenger PhysicalArm Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

def OrdinarySignedQuadSnapshot {State:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)(lam:ℝ):Prop:=
    ∃ν:ProbabilityMeasure State,∀(R:ℕ→ℝ)(rp:∀n,0<R n),Tendsto R atTop atTop→
       Tendsto (fun n=>E.probabilityLaw (R n) (rp n) (nearCriticalProbability lam (R n))) atTop (𝓝 ν)

theorem ordinary_snapshot_yields_samples {State:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State}(E:ShortcutCompactQuadStateEncoding D)
    {lam c:ℝ}(single:OrdinarySignedQuadSnapshot E lam)(arc:ShortcutArcStraightening PhysicalPlane)
    (paper:CriticalPaperLimits centerDisk)(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    SignedReferenceCorrelations lam:=by
  obtain ⟨ν,V⟩:=single
  intro m mp y inj
  let : Nontrivial (Fin (m+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
  apply physical_samples_of_ordinary_paths y inj lam
  intro r rp sep
  let f:Unit→NearCriticalMultipointPath (physicalSampleMarks y) 0 lam:=fun _=>physicalSamplePath y lam
  obtain ⟨b,hb,C,q,T,C0,qp,q1,T1,micro,ord⟩:=true_common_ports f paper hc disk r rp
  have sep':Pairwise fun i j=>4*b<dist (physicalSampleMarks y i) (physicalSampleMarks y j):=fun _ _ h=>
    (mul_le_mul_of_nonneg_left hb.2 (by norm_num:0≤(4:ℝ))).trans_lt (sep h)
  obtain ⟨W⟩:=plane_macro_at_one_signed_state E ν arc paper hc disk f (fun _=>V)
  obtain ⟨A,H⟩:=unrestricted_mass_from_ordinary_disk_laws f hb.1 hc C0 sep' qp q1 T1 micro ord (plane_law_of_weak_state W hb.1 sep')
  exact ⟨A,H ()⟩

#print axioms ordinary_snapshot_yields_samples
end KiwiLean.R404.Triangular.RecordCross
