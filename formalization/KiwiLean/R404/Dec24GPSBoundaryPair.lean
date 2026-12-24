import KiwiLean.R404.Dec24BoundaryMetricSource
import KiwiLean.R404.Dec24BoundaryFiniteReads
import KiwiLean.R404.Dec24JointPhysicalGraphLaw
import KiwiLean.R404.Dec23RealSignedStatesFromIntegerDisk
/-! Read the *joint* actual native critical/signed states on every real
mesh from the ordinary external probability limit of the two measurements
at integer mesh, using the same two configurations out of one common
mark field. These are probability measures on whole states, not lists
of threshold events or pairs of independent marginal laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
/-- The order on arbitrary GPS Definition 2.1 boundary-metric quads. -/
def boundOrder (a b : GPSBoundary.BoundaryTest GPSPlane.Plane) : Prop :=
  (a,b) ∈ interior {z : GPSBoundary.BoundaryTest GPSPlane.Plane × GPSBoundary.BoundaryTest GPSPlane.Plane |
    GPSQuad.embeddedOrder z.1.raw z.2.raw}
instance : GPSHereditary.OpenUpper boundOrder where
  above_open _ := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
abbrev Bound := GPSHereditary.State boundOrder
instance : MeasurableSpace Bound := borel Bound
instance : BorelSpace Bound := ⟨rfl⟩
structure SourceSnapshots where
  encode : ℕ → Config → Bound
  physical : ∀ n w (F:GPSBoundary.BoundaryTest GPSPlane.Plane), F∈(encode n w).crossed ↔
    GPSQuad.embeddedCrossed (⋃ z ∈ openSites w, tile (n+1:ℕ) z) F.raw
theorem SourceSnapshots.continuous (S:SourceSnapshots)(n:ℕ) : Continuous (S.encode n) :=
  GPSQuad.continuous_any_physical_record (exact_local_tiles (by exact_mod_cast Nat.zero_lt_succ n))
    GPSBoundary.BoundaryTest.raw (S.encode n) (S.physical n)
theorem SourceSnapshots.measurable (S:SourceSnapshots)(n:ℕ) : Measurable (S.encode n) := (S.continuous n).measurable

theorem source_functional : Function.Injective
    (fun z : closure (GPSBoundary.sideMatched boundOrder GPSBoundary.BoundaryTest.raw) => z.val.1) := by
  intro a b eq
  change a.val.1 = b.val.1 at eq
  apply Subtype.ext
  apply Prod.ext eq
  apply GPSHereditary.State.ext_crossed
  ext q
  exact (GPSBoundary.boundary_record_read a.2 q).trans
    ((show GPSBoundary.fromChart q ∈ a.val.1.crossed ↔ GPSBoundary.fromChart q ∈ b.val.1.crossed by rw [eq]).trans
      (GPSBoundary.boundary_record_read b.2 q).symm)
def SourceSnapshots.two (S : SourceSnapshots) (i : ℕ) (u : Config×Config) : Bound×Bound :=
  (S.encode i u.1,S.encode i u.2)
theorem SourceSnapshots.measurable_two (S : SourceSnapshots) (i : ℕ) : Measurable (S.two i) :=
  ((S.measurable _).comp measurable_fst).prodMk ((S.measurable _).comp measurable_snd)
theorem SourceSnapshots.synchronized (S:SourceSnapshots)(r:ℝ)(w:Config) :
    (S.encode ⌊r⌋₊ w,GPSPlane.encode (integerRadius r) (integerRadius_pos r) w) ∈
      GPSBoundary.sideMatched boundOrder GPSBoundary.BoundaryTest.raw :=
  ⟨_,S.physical ⌊r⌋₊ w,fun q=>encode_exact _ (integerRadius_pos r) w q⟩
variable [MetrizableSpace Bound]
local instance boundaryPairMetric : MetricSpace Bound := TopologicalSpace.metrizableSpaceMetric Bound
local instance boundaryNativeSecondCountable : SecondCountableTopology State :=
  (GPSQuad.quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
def SourceSnapshots.pairOf (S:SourceSnapshots) (i:ℕ) (p q : Bias) : ProbabilityMeasure (Bound × Bound) :=
  (markPair p q).map (S.two i)

/-- The single limit on the right works for *all* cofinal real meshes.
The sole weak-law input lives in the original four-corner boundary-metric quad
space at integer meshes; the finite encodings are actual Voronoi tiles. -/
theorem SourceSnapshots.real_pair (S:SourceSnapshots) (t : ℝ) (u : ProbabilityMeasure (Bound × Bound))
    (ordinary : Tendsto (fun r : ℝ => S.pairOf ⌊r⌋₊
      critical (nearCriticalProbability t r)) atTop (𝓝 u)) :
    ∃ m : ProbabilityMeasure (State × State), ∀ (R : ℕ → ℝ) (rp : ∀ i, 0 < R i),
      Tendsto R atTop atTop → Tendsto (fun i => pairOfStates (R i) (rp i) critical
        (nearCriticalProbability t (R i))) atTop (𝓝 m) := by
  let p := fun r : ℝ => markPair critical (nearCriticalProbability t r)
  let ext := fun r : ℝ => S.two ⌊r⌋₊
  let nat := fun r : ℝ => encodeTwo (integerRadius r) (integerRadius_pos r)
  obtain ⟨m,weak⟩ := PhysicalGraphLaw.coupled_record_projection (A:=Bound) (B:=GPSPlane.State)
    (GPSBoundary.sideMatched boundOrder GPSBoundary.BoundaryTest.raw) source_functional ext nat
    (fun r => S.measurable_two _) (fun r => (continuous_encodeTwo _ _).measurable)
    (fun r w => ⟨S.synchronized r w.1,S.synchronized r w.2⟩) p u ordinary
  refine ⟨m,?_⟩
  intro R rp big
  let cs := fun i : ℕ => (⟨(integerRadius (R i):ℝ)/R i,div_pos (integerRadius_pos _) (rp i)⟩:Factor)
  have sc : Tendsto cs atTop (𝓝 ⟨1,zero_lt_one⟩) := tendsto_subtype_rng.mpr (integerRadius_ratio.comp big)
  apply rounding_two_observations R rp cs sc (fun i=>p (R i))
  apply (weak.comp big).congr
  intro i
  have sz : (cs i).val * R i = integerRadius (R i) := div_mul_cancel₀ _ (rp i).ne'
  have same {a b : ℝ} (eq : a=b) (ha : 0<a) (hb : 0<b) :
        (p (R i)).map (encodeTwo a ha) = (p (R i)).map (encodeTwo b hb) := by cases eq;rfl
  exact same sz.symm _ _
#print axioms SourceSnapshots.real_pair
end KiwiLean.R404.Triangular.DiskThreshold
