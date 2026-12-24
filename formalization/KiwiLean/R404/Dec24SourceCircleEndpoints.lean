import KiwiLean.R404.Dec24DiskBoundaryCoasts
import KiwiLean.R404.Dec24PublishedLatentDisk
/-! Original DGLZ circle-loop boundary geometry is enough: the filled
domain inclusions for the radius conversion are now proved. The input
clock source lives on the full-gauge separated class of the original
four-corner quadrilaterals; the critical projection is not reduced to
the smaller native signed-test topology. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
variable [MetrizableSpace SepBound]
local instance sourceCircleMetric : MetricSpace SepBound := metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem mixed_from_published_circle_boundary
    {D:ℝ→Set Site}{C d:ℝ}(circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) (t:ℝ) :
    ∃ Q:ProbabilityMeasure (Bound×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i),Tendsto R atTop atTop →
     Tendsto (fun i=>ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩:ProbabilityMeasure (Site→ℝ))
       (fun z=>(boundaryFullEncode (R i) (rp i) (shortcutThresholdConfig critical z),
         GPSPlane.encode (R i) (rp i) (shortcutThresholdConfig (nearCriticalProbability t (R i)) z)))) atTop (𝓝 Q) :=
  mixed_from_separated_published_disk (Clock.disk_domains_of_boundary_circles circles) positive sharp P t
#print axioms mixed_from_published_circle_boundary
end KiwiLean.R404.Triangular.DiskThreshold
