import KiwiLean.R404.Dec24ContinuousTiltWindow
import KiwiLean.R404.Dec24MovingPublishedPair
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
/-! Source-facing family of coupled critical and signed continuum probabilities:
continuous in real tilt λ and weakly approximated uniformly on each compact
range by the genuine same-uniform finite-mesh laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory GPSPlane GPSQuad GPSMarks KiwiLean.R398.Arm TopologicalSpace
open scoped ENNReal Topology
variable [MetrizableSpace SepBound]
local instance continuousSepMetric : MetricSpace SepBound := metrizableSpaceMetric SepBound
variable {T:Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem joint_continuous_from_published_circle_boundary
    {D:ℝ→Set Site}{C d:ℝ}(circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d)
    (P:PublishedBoundaryPath separatedToRaw literalSource (fun n=>Clock.weight (Clock.diskExit n)) T) :
    ∃ Q:ℝ→ProbabilityMeasure (Bound×State),Continuous Q ∧
     (∀ t,Tendsto (fun x:Mesh=>(markPair critical x.2).map (mixedEncode x.1.val x.1.property)) (linearWindow t) (𝓝 (Q t))) ∧
     ∀ F:ProbabilityMeasure (Bound×State)→ℝ,Continuous F →∀ K:Set ℝ, IsCompact K→∀ e:ℝ,0<e→
     ∃ M:ℕ,∀ x:Mesh,(M:ℝ)≤x.1.val → rawNormalized x∈K → 
       |F ((markPair critical x.2).map (mixedEncode x.1.val x.1.property))-F (Q (rawNormalized x))|<e := by
  let : MetrizableSpace Bound:=separatedToRaw.symm.isEmbedding.metrizableSpace
  let : MetricSpace Bound:=metrizableSpaceMetric Bound
  let : MetricSpace State:=metrizableSpaceMetric State
  let : SecondCountableTopology State:=(quad_state_compact_metric (X:=GPSPlane.Plane)).2.2
  have weak:=mixed_all_roaming_meshes (P.toPrior separatedToRaw literalSource _) positive
    ((Clock.center_from_physical_annuli (Clock.disk_domains_of_boundary_circles circles) positive sharp).comp tendsto_natCast_atTop_atTop)
  choose Q hQ using weak
  exact ⟨Q,continuous_roaming_limit hQ,hQ,fun _ F _ K _ e=>uniform_roaming_observable hQ F K e⟩
#print axioms joint_continuous_from_published_circle_boundary
end KiwiLean.R404.Triangular.DiskThreshold
