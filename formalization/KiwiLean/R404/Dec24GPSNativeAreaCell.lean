import KiwiLean.R404.Dec24GPSCellMapping
import KiwiLean.R404.Dec24GPSFiniteAreaMetric

/-! The GPS topology is the actual weak topology on *finite*, possibly
zero, measures; take its Borel sigma field when randomising that space.
No separately postulated metric realization or measurable projection is
required to read a fixed Borel continuity cell from the published joint law. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Topology

theorem finite_area_measurable_of_continuous {Z E : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : Z → FiniteMeasure E} (ca : Continuous A) : Measurable A := by
  have closed (s : Set E) (hs : IsClosed s) : Measurable (fun z => (A z : Measure E) s) := by
    exact ENNReal.measurable_of_tendsto
      (fun n => ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction (hs.apprSeq n)).comp ca).measurable)
      (tendsto_pi_nhds.mpr (fun z => HasOuterApproxClosed.tendsto_lintegral_apprSeq hs (A z : Measure E)))
  have raw : Measurable (fun z => (A z : Measure E)) :=
    Measurable.measure_of_isPiSystem ((BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed closed (closed univ isClosed_univ)
  exact raw.subtype_mk

section
variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]

/- The probability law of the pair uses Borel sets of the product of the
ordinary state topology and the usual weak topology on finite measures. -/
local instance weakPairMeasurable : MeasurableSpace (X × FiniteMeasure E) := borel _
local instance weakPairBorel : BorelSpace (X × FiniteMeasure E) := ⟨rfl⟩

theorem published_state_area_cell
    {μn : ℕ → ProbabilityMeasure (X × FiniteMeasure E)} {μ : ProbabilityMeasure (X × FiniteMeasure E)}
    (weak : Tendsto μn atTop (𝓝 μ)) (cell : Set E) (ms : MeasurableSet cell)
    (edge : (μ : Measure (X × FiniteMeasure E)) {w | (w.2 : Measure E) (frontier cell) ≠ 0} = 0) :
    Tendsto (fun n => (μn n).map (fun w => (w.1,(w.2 : Measure E).real cell))) atTop
      (𝓝 (μ.map (fun w => (w.1,(w.2 : Measure E).real cell)))) := by
  let : MetrizableSpace (FiniteMeasure E) := finite_area_compatible_metric
  let : MetricSpace (FiniteMeasure E) := metrizableSpaceMetric _
  exact critical_state_and_fixed_cell weak Prod.fst continuous_fst Prod.snd continuous_snd
    (finite_area_measurable_of_continuous (E := E) continuous_snd) cell ms edge

end
#print axioms finite_area_measurable_of_continuous
#print axioms published_state_area_cell
end KiwiLean.R404.UnmarkedArea
end
