import KiwiLean.R404.Dec24PhysicalDiskCircles
import KiwiLean.R404.Dec24GPSLiteralTileState
import KiwiLean.R404.Dec24PublishedCompatibleClock
/-! Published normalizations need not agree at finite meshes: the actual
annulus arm law on designated discrete circles yields the limit needed
by the original Euclidean-distance clock, whose sole process input is
an ordinary unmarked integer near-critical J1 trajectory. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem critical_signed_pair_from_published_disk_inputs (h:Z≃ₜBound)
    {D:ℝ→Set Site}{C d:ℝ}(geom:Clock.DiskDomains D C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath h literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) (t:ℝ) :
    ∃ m:ProbabilityMeasure (State×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i), Tendsto R atTop atTop →
      Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 m) := by
  let ds:Clock.DiskInput Clock.diskExit 0 d := {
    positive:=positive
    rim:=Filter.Eventually.of_forall (fun n=>by simp)
    asymptotic:=Clock.center_from_physical_annuli geom positive sharp }
  exact real_pair_from_published_metric h literalSource P ds t
#print axioms critical_signed_pair_from_published_disk_inputs
end KiwiLean.R404.Triangular.DiskThreshold
