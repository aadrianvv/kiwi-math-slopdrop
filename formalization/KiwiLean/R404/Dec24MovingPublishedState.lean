import KiwiLean.R404.Dec24MovingPairLaw
import KiwiLean.R404.Dec24DiskBoundaryCoasts
/-! Source-facing moving-bias specialization. The native signed marginal
is *the* single probability law for all near-critical spatial paths
(normalized bias → λ); its opposite signs may alternate even when λ=0.
The mixed law is available on actual shared uniform labels if needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open TopologicalSpace Set Filter Topology MeasureTheory GPSPlane GPSMarks GPSQuad KiwiLean.R398.Arm
open scoped ENNReal
theorem mixed_signed_marginal (x:Mesh)(p:Bias):
  ((markPair p x.2).map (mixedEncode x.1.val x.1.property)).map Prod.snd=meshStateLaw x := by
  apply Subtype.ext
  change ((markLaw.map (setPair p x.2)).map (mixedEncode x.1.val x.1.property)).map Prod.snd=
    (siteLaw x.2).map (encode x.1.val x.1.property)
  rw [Measure.map_map measurable_snd (continuous_mixedEncode _ _).measurable,
      Measure.map_map (measurable_snd.comp (continuous_mixedEncode _ _).measurable) (measurable_setPair _ _),
      ←(measurePreserving_configuration x.2).map_eq,
      Measure.map_map (continuous_encode _ _).measurable (measurePreserving_configuration x.2).measurable]
  rfl

variable [MetrizableSpace SepBound]
local instance movingSepMetric : MetricSpace SepBound := TopologicalSpace.metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem moving_state_from_published_circle_boundary
    {D:ℝ→Set Site}{C d:ℝ}(circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) (t:ℝ) :
    ∃ ν:ProbabilityMeasure State,∀ H:NearCriticalSpatialPath t,∀(R:ℕ→ℝ)(rp:∀i,0<R i),Tendsto R atTop atTop →
     Tendsto (fun i=>meshStateLaw (⟨R i,rp i⟩,H.p (R i))) atTop (𝓝 ν) := by
  let : MetrizableSpace Bound:=separatedToRaw.symm.isEmbedding.metrizableSpace
  obtain ⟨Q,full⟩:=mixed_all_roaming_meshes (P.toPrior separatedToRaw literalSource _) positive
    ((Clock.center_from_physical_annuli (Clock.disk_domains_of_boundary_circles circles) positive sharp).comp tendsto_natCast_atTop_atTop) t
  have projected:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q full (continuous_snd:Continuous (Prod.snd:Bound×State→State))
  have weak:Tendsto meshStateLaw (linearWindow t) (𝓝 (Q.map Prod.snd)) :=
    projected.congr (fun x=>mixed_signed_marginal x critical)
  exact ⟨Q.map Prod.snd,fun H R rp big=>weak.comp (path_linearWindow H R rp big)⟩
#print axioms mixed_signed_marginal
#print axioms moving_state_from_published_circle_boundary
end KiwiLean.R404.Triangular.DiskThreshold
