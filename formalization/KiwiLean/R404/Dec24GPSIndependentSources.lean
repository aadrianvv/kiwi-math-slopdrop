import KiwiLean.R404.Dec24GPSCommonMarginal
import KiwiLean.R404.Dec24GPSOpenAnnulus

/-! No synchronization of separately stated ordinary critical scaling limits
is required. Each single-annulus limit lives on the critical marginal of
any jointly convergent state/sign record on the actual same configurations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal KiwiLean.R404.UnmarkedArea
open scoped ENNReal NNReal Topology
local notation "E" => ℝ × ℝ

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
local instance sourceJoinedBorel : MeasurableSpace (X × FiniteMeasure E) := borel _
local instance sourceJoinedBorel' : BorelSpace (X × FiniteMeasure E) := ⟨rfl⟩

omit [SecondCountableTopology X] in
theorem independent_source_marginals (T : E ≃ₜ E) (Q : ProbabilityMeasure (X × Y))
    (crit : ℕ → ArmLabels → X) (sign : ℕ → ArmLabels → Y)
    (mc : ∀ n, Measurable (crit n)) (ms : ∀ n, Measurable (sign n))
    (joint : Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels)
       (fun z => (crit n z,sign n z))) atTop (𝓝 Q))
    {I : Type*} (R : ℕ → ℝ) (b : I → ℝ) (c : I → EuclideanSpace ℝ (Fin 2)) (a : ℕ → ℝ≥0)
    (G : I → ProbabilityMeasure X) (area : I → X → FiniteMeasure E)
    (ma : ∀ i, Measurable (fun x => (x,area i x)))
    (native : ∀ i, Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels)
       (originalOpenRecord T (crit n) (R n) (b i) (c i) (a n))) atTop
       (𝓝 ((G i).map (fun x => (x,area i x))))) :
    ∀ i, G i = Q.map Prod.fst := by
  let P : ProbabilityMeasure ArmLabels := ⟨shortcutUniformProduct,inferInstance⟩
  have C := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ joint
    (continuous_fst : Continuous (Prod.fst : X × Y → X))
  have raw : Tendsto (fun n => P.map (crit n)) atTop (𝓝 (Q.map Prod.fst)) := by
    refine C.congr (fun n => ?_)
    apply Subtype.ext
    exact Measure.map_map measurable_fst ((mc n).prodMk (ms n))
  intro i
  exact same_critical_marginal P (fun n => originalOpenRecord T (crit n) (R n) (b i) (c i) (a n))
    (fun n => measurable_originalOpenRecord T (crit n) (mc n) _ _ _ _)
    (Q.map Prod.fst) (G i) (area i) (ma i) raw (native i)

#print axioms independent_source_marginals
end KiwiLean.R404.Triangular.RecordCross
end
