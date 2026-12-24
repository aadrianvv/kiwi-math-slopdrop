import KiwiLean.R404.Dec24MovingPublishedState
/-! Full shared-label measurable pair at moving biases, for use by a
finite stencil whose critical occupation is a measurable functional on the
*full* published critical state. The same Q is used before choosing the
path. This is stronger than convergence of its two marginals. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory GPSPlane GPSMarks KiwiLean.R398.Arm TopologicalSpace
open scoped ENNReal Topology
variable [MetrizableSpace SepBound]
local instance movingPairSepMetric : MetricSpace SepBound := metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem moving_pair_from_published_circle_boundary
    {D:ℝ→Set Site}{C d:ℝ}(circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) (t:ℝ) :
    ∃ Q:ProbabilityMeasure (Bound×State),∀ H:NearCriticalSpatialPath t,∀(R:ℕ→ℝ)(rp:∀i,0<R i),Tendsto R atTop atTop →
     Tendsto (fun i=>ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩:ProbabilityMeasure (Site→ℝ))
       (fun z=>(boundaryFullEncode (R i) (rp i) (shortcutThresholdConfig critical z),
         GPSPlane.encode (R i) (rp i) (shortcutThresholdConfig (H.p (R i)) z)))) atTop (𝓝 Q) := by
  let : MetrizableSpace Bound:=separatedToRaw.symm.isEmbedding.metrizableSpace
  obtain ⟨Q,full⟩:=mixed_all_roaming_meshes (P.toPrior separatedToRaw literalSource _) positive
    ((Clock.center_from_physical_annuli (Clock.disk_domains_of_boundary_circles circles) positive sharp).comp tendsto_natCast_atTop_atTop) t
  refine ⟨Q,fun H R rp big=>?_⟩
  apply (full.comp (path_linearWindow H R rp big)).congr
  intro i
  exact (mixed_labels_exact (R i) (rp i) critical (H.p (R i))).symm
#print axioms moving_pair_from_published_circle_boundary
end KiwiLean.R404.Triangular.DiskThreshold
