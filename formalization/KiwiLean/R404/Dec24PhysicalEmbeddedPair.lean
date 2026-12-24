import KiwiLean.R404.Dec24FullEmbeddedTileState
import KiwiLean.R404.Dec24JointPhysicalGraphLaw
import KiwiLean.R404.Dec23RealSignedStatesFromIntegerDisk
/-! Read the *joint* actual native critical/signed states on every real
mesh from the ordinary external probability limit of the two measurements
at integer mesh, using the same two configurations out of one common
mark field. These are probability measures on whole states, not lists
of threshold events or pairs of independent marginal laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real TopologicalSpace MeasureTheory GPSMarks GPSPlane
open scoped ENNReal Topology
abbrev Full := GPSQuad.FullState GPSPlane.Plane
instance : MeasurableSpace Full := borel Full
instance : BorelSpace Full := ⟨rfl⟩
def fullEncode (R : ℝ) (rp : 0 < R) : Config → Full := GPSQuad.fullTileState (X:=GPSPlane.Plane) (T:=GPSPlane.tile R) (exact_local_tiles rp)
theorem continuous_fullEncode (R : ℝ) (rp : 0 < R) : Continuous (fullEncode R rp) :=
  GPSQuad.continuous_fullTileState (X:=GPSPlane.Plane) (T:=GPSPlane.tile R) (exact_local_tiles rp)
def fullEncodeTwo (R : ℝ) (rp : 0 < R) (w : Config × Config) : Full × Full :=
  (fullEncode R rp w.1,fullEncode R rp w.2)
theorem continuous_fullEncodeTwo (R : ℝ) (rp : 0 < R) : Continuous (fullEncodeTwo R rp) :=
  ((continuous_fullEncode _ _).comp continuous_fst).prodMk ((continuous_fullEncode _ _).comp continuous_snd)

variable [MetrizableSpace Full]
local instance fullMetric : MetricSpace Full := TopologicalSpace.metrizableSpaceMetric Full
local instance nativeSecondCountable : SecondCountableTopology State :=
  (GPSQuad.quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
def fullPairOfStates (R : ℝ) (rp : 0 < R) (p q : Bias) : ProbabilityMeasure (Full × Full) :=
  (markPair p q).map (fullEncodeTwo R rp)

/-- The single limit on the right works for *all* cofinal real meshes.
The sole weak-law input lives in the original full parametrized-quad
space at integer meshes; the finite encodings are actual Voronoi tiles. -/
theorem real_pair_from_full_integer (t : ℝ) (u : ProbabilityMeasure (Full × Full))
    (ordinary : Tendsto (fun r : ℝ => fullPairOfStates (integerRadius r) (integerRadius_pos r)
      critical (nearCriticalProbability t r)) atTop (𝓝 u)) :
    ∃ m : ProbabilityMeasure (State × State), ∀ (R : ℕ → ℝ) (rp : ∀ i, 0 < R i),
      Tendsto R atTop atTop → Tendsto (fun i => pairOfStates (R i) (rp i) critical
        (nearCriticalProbability t (R i))) atTop (𝓝 m) := by
  let p := fun r : ℝ => markPair critical (nearCriticalProbability t r)
  let ext := fun r : ℝ => fullEncodeTwo (integerRadius r) (integerRadius_pos r)
  let nat := fun r : ℝ => encodeTwo (integerRadius r) (integerRadius_pos r)
  obtain ⟨m,weak⟩ := PhysicalGraphLaw.coupled_record_projection (A:=Full) (B:=GPSPlane.State)
    (GPSQuad.embeddedPhysicalRecords (@GPSQuad.strictEmbeddedOrder GPSPlane.Plane _))
    (GPSQuad.embedded_restriction_injective (@GPSQuad.strictEmbeddedOrder GPSPlane.Plane _)) ext nat
    (fun r => (continuous_fullEncodeTwo _ _).measurable)
    (fun r => (continuous_encodeTwo _ _).measurable)
    (fun r w => ⟨GPSQuad.full_native_synchronized (exact_local_tiles (integerRadius_pos r)) w.1,
      GPSQuad.full_native_synchronized (exact_local_tiles (integerRadius_pos r)) w.2⟩) p u ordinary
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
#print axioms real_pair_from_full_integer
end KiwiLean.R404.Triangular.DiskThreshold
