import KiwiLean.R404.Dec26OrdinaryGraphRead

/-! Moving the finite experiment through any measure-preserving map
does not change its ordinary weak graph law. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Set Filter MeasureTheory
open scoped ENNReal Topology
variable {Ω Γ E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] [MetricSpace E] [MetricSpace Y]
    [MeasurableSpace E] [MeasurableSpace Y] [BorelSpace E] [BorelSpace Y]
    [SecondCountableTopology E] [SecondCountableTopology Y] [CompleteSpace E] [CompleteSpace Y]

theorem graph_read_after_sampling (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Measure Γ) [IsProbabilityMeasure π] (ν : Measure E) [IsProbabilityMeasure ν]
    (Z : ℕ → Γ → E × Y) (mz : ∀ n, Measurable (Z n))
    (S : ℕ → Ω → Γ) (sp : ∀ n, MeasurePreserving (S n) μ π)
    (X : Ω → E) (mx : Measurable X) (g : E → Y) (mg : Measurable g)
    (weak : TendstoInDistribution Z atTop (fun x => (x,g x)) (fun _ => π) ν)
    (first : TendstoInMeasure μ (fun n z => (Z n (S n z)).1) atTop X) :
    TendstoInMeasure μ (fun n z => (Z n (S n z)).2) atTop (fun z => g (X z)) := by
  apply graph_read_of_weak μ ν (fun n => Z n ∘ S n) (fun n => (mz n).comp (sp n).measurable) X mx g mg _ first
  refine ⟨fun n => ((mz n).comp (sp n).measurable).aemeasurable,weak.aemeasurable_limit,?_⟩
  apply weak.tendsto.congr
  intro n
  apply Subtype.ext
  exact ((congrArg (fun m : Measure Γ => m.map (Z n)) (sp n).map_eq.symm).trans
    (Measure.map_map (mz n) (sp n).measurable))

#print axioms graph_read_after_sampling
end KiwiLean.R404.OrdinaryGraph
end
