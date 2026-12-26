import KiwiLean.R404.Dec26OrdinaryConditionalSampler
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A sequence of ordinary loop observations lifted back, on one
probability space, to the actual same-field sequence. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Function Set Filter MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Topology
variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S] [StandardBorelSpace S]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem coupled_original_fields (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Measure S) [IsProbabilityMeasure π] (f : ℕ → S → E) (mf : ∀ n, Measurable (f n))
    (U : ℕ → Ω → E) (law : ∀ n, MeasurePreserving (U n) μ (π.map (f n)))
    (X : Ω → E) (mx : Measurable X) (base : TendstoInMeasure μ U atTop X) :
    ∃ F : ℕ → Ω × I → S, (∀ n, MeasurePreserving (F n) (μ.prod volume) π) ∧
      TendstoInMeasure (μ.prod (volume : Measure I)) (fun n z => f n (F n z)) atTop (X ∘ Prod.fst) := by
  choose F mp same using fun n => sample_over_observation μ π (f n) (mf n) (U n) (law n)
  refine ⟨F,mp,?_⟩
  have P : MeasurePreserving (Prod.fst : Ω × I → Ω) (μ.prod volume) μ := measurePreserving_fst
  have base' : TendstoInMeasure (μ.prod (volume : Measure I)) (fun n z => U n z.1) atTop (X ∘ Prod.fst) := by
    intro ε ep
    apply (base ε ep).congr
    intro n
    exact (P.measure_preimage (measurableSet_le measurable_const ((law n).measurable.edist mx)).nullMeasurableSet).symm
  exact base'.congr_left fun n => (Filter.EventuallyEq.symm (same n))

#print axioms coupled_original_fields
end KiwiLean.R404.OrdinaryGraph
end

