import KiwiLean.R404.Dec24SeparatedDiskSource
import KiwiLean.R404.Dec24LatentCriticalEndpoint
/-! Published clock input on the original separated space. Unlike a
projection onto two chart states, this endpoint retains the full
critical state for the single-annulus GPS area functional. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
variable [MetrizableSpace SepBound]
local instance sepLatentSourceMetric : MetricSpace SepBound := metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem mixed_from_separated_published_disk
    {D:ℝ→Set Site}{C d:ℝ}(geom:Clock.DiskDomains D C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) (t:ℝ) :
    ∃ Q:ProbabilityMeasure (Bound×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i),Tendsto R atTop atTop →
     Tendsto (fun i=>ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩:ProbabilityMeasure (Site→ℝ))
       (fun z=>(boundaryFullEncode (R i) (rp i) (shortcutThresholdConfig critical z),
         GPSPlane.encode (R i) (rp i) (shortcutThresholdConfig (nearCriticalProbability t (R i)) z)))) atTop (𝓝 Q) := by
  let : MetrizableSpace Bound := separatedToRaw.symm.isEmbedding.metrizableSpace
  exact mixed_ordinary_all_meshes (P.toPrior separatedToRaw literalSource _) positive
    ((Clock.center_from_physical_annuli geom positive sharp).comp tendsto_natCast_atTop_atTop) t
#print axioms mixed_from_separated_published_disk
end KiwiLean.R404.Triangular.DiskThreshold
