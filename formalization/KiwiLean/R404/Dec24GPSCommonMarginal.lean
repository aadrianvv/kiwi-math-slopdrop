import KiwiLean.R404.Dec24GPSNativeAtomicLaw

/-! No matching of critical state marginals needs to be assumed when two
published theorems use different presentations of the limiting probability
space. Project the same sampled finite record and use uniqueness of law. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Filter MeasureTheory
open scoped Topology

variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
local instance sourceJoinedBorel : MeasurableSpace (X × FiniteMeasure E) := borel _
local instance sourceJoinedBorel' : BorelSpace (X × FiniteMeasure E) := ⟨rfl⟩

private theorem component_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : ProbabilityMeasure A) (f : A → B) (g : B → C) (mf : Measurable f) (mg : Measurable g) :
    (P.map f).map g = P.map (fun x => g (f x)) := by
  apply Subtype.ext
  exact Measure.map_map mg mf

theorem same_critical_marginal {Z : Type*} [MeasurableSpace Z] (μ : ProbabilityMeasure Z)
    (raw : ℕ → Z → X × FiniteMeasure E) (mr : ∀ n, Measurable (raw n))
    (Q G : ProbabilityMeasure X) (area : X → FiniteMeasure E)
    (ma : Measurable (fun x => (x,area x)))
    (state : Tendsto (fun n => μ.map (fun z => (raw n z).1)) atTop (𝓝 Q))
    (annulus : Tendsto (fun n => μ.map (raw n)) atTop (𝓝 (G.map (fun x => (x,area x))))) :
    G = Q := by
  have conv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ annulus
    (continuous_fst : Continuous (Prod.fst : X × FiniteMeasure E → X))
  have p := component_map G (fun x => (x,area x)) Prod.fst ma continuous_fst.measurable
  have idr : (G.map (fun x => (x,area x))).map Prod.fst = G := by
    rw [p]
    apply Subtype.ext
    exact Measure.map_id
  rw [idr] at conv
  apply tendsto_nhds_unique _ state
  exact conv.congr (fun n => component_map μ _ _ (mr n) continuous_fst.measurable)

#print axioms same_critical_marginal
end KiwiLean.R404.UnmarkedArea
end
