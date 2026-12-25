import KiwiLean.R404.RingSingleRecordLaw
import KiwiLean.R404.Dec24GPSLiteralTileState
import KiwiLean.R404.Dec24SeparatedDiskSource
import KiwiLean.R404.Dec23AnchorMeshDilation
/-! # GPS Theorem 9.5: static transfer on the literal separated four-corner boundary gauge
This is only the finite-state translation of the published weak limit: the
external probability law is explicitly required, on one sequence of Bernoulli
parameters. No J1 path, moving time, joint state law or coordinatewise crossing
assumptions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane GPSBoundary
open scoped ENNReal Topology
def fixedPlaneOriginal (q:ℕ→Bias) (n:ℕ):ProbabilityMeasure SepBound:=
  ProbabilityMeasure.map (⟨siteLaw (q n),inferInstance⟩:ProbabilityMeasure Config)
    (fun w=>separatedToRaw.symm (literalSource.encode n w))
theorem native_of_gps_static_slice [MetrizableSpace SepBound] (q:ℕ→Bias) {u:ProbabilityMeasure SepBound}
    (slice:Tendsto (fixedPlaneOriginal q) atTop (𝓝 u)):
    ∃v:ProbabilityMeasure State,Tendsto (natBiasLaw q) atTop (𝓝 v):=by
  let : MetrizableSpace Bound:=separatedToRaw.symm.isEmbedding.metrizableSpace
  let : MetricSpace Bound:=TopologicalSpace.metrizableSpaceMetric Bound
  let p : ℕ→ProbabilityMeasure Config:=fun n=>(⟨siteLaw (q n),inferInstance⟩:ProbabilityMeasure Config)
  have raw:Tendsto (fun n=>ProbabilityMeasure.map (p n) (literalSource.encode n)) atTop (𝓝 (u.map separatedToRaw)):=by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ slice separatedToRaw.continuous).congr
    intro n
    apply Subtype.ext
    change (((p n:Measure Config).map _).map separatedToRaw)=(p n:Measure Config).map _
    have mg : Measurable (fun w:Config=>separatedToRaw.symm (literalSource.encode n w)) :=
      separatedToRaw.symm.continuous.measurable.comp (literalSource.measurable n)
    rw [Measure.map_map separatedToRaw.continuous.measurable mg]
    congr 1
    funext w
    exact separatedToRaw.apply_symm_apply _
  exact PhysicalGraphLaw.one_record_projection (A:=Bound) (B:=GPSPlane.State) (I:=ℕ) (W:=Config)
    (sideMatched boundOrder BoundaryTest.raw) source_functional
    literalSource.encode (fun n=>GPSPlane.encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n))
    literalSource.measurable (fun n=>(continuous_encode _ _).measurable)
    (fun n w=>⟨_,literalSource.physical n w,fun z=>encode_exact _ (by exact_mod_cast Nat.zero_lt_succ n) w z⟩) p _ raw
#print axioms native_of_gps_static_slice
end KiwiLean.R404.Triangular.DiskThreshold
