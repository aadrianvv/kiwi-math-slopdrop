import KiwiLean.R404.Dec24PrintedCircleProvider
import KiwiLean.R404.Dec24MovingPublishedState
/-! Read the native signed marginal from the actual shared-label pair.
The same law is chosen before the cofinal mesh or the approaching bias.
The clock comparison is proved on symmetric integer intervals; no clock family
on every translated interval is needed for either marginal or the joint law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace Topology MeasureTheory GPSMarks GPSPlane
open scoped ENNReal
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem Published98.signed_from_circle_clock {h:Z≃ₜBound}
    (P:Published98 h (fun n=>Clock.weight (Clock.diskExit n)) T) {D:ℝ→Set Site} {C d:ℝ}
    (circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C)(positive:0<d)
    (sharp:Clock.Sharp (fun R=>Clock.annularWeight (D R)) d) (t:ℝ):
    ∃ ν:ProbabilityMeasure State,∀ H:NearCriticalSpatialPath t,∀(R:ℕ→ℝ)(rp:∀i,0<R i),
      Tendsto R atTop atTop → Tendsto (fun i=>meshStateLaw (⟨R i,rp i⟩,H.p (R i))) atTop (𝓝 ν) := by
  let : MetrizableSpace Bound:=h.symm.isEmbedding.metrizableSpace
  obtain ⟨Q,full⟩:=P.physical_from_circle_clock circles positive sharp t
  refine ⟨Q.map Prod.snd,fun H R rp big=>?_⟩
  have E:=full H R rp big
  simp_rw [mixed_labels_exact] at E
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q E
    (continuous_snd:Continuous (Prod.snd:Bound×State→State))).congr
    (fun i=>mixed_signed_marginal (⟨R i,rp i⟩,H.p (R i)) KiwiLean.R398.Arm.critical)
#print axioms Published98.signed_from_circle_clock
end KiwiLean.R404.Triangular.DiskThreshold
