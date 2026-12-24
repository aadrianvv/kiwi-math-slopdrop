import KiwiLean.R403Koopman
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! A jointly continuous hull action induces strongly continuous Koopman
operators on the actual L² space. -/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [AddCommGroup E] [TopologicalSpace E] [MeasurableSpace E]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

theorem continuous_koopman (a : Action E μ)
    (ha : Continuous (fun z : E × X ↦ a.τ z.1 z.2)) (f : Lp ℂ 2 μ) :
    Continuous (fun y ↦ a.koopman y f) := by
  let c (y : E) : C(X,X) := ⟨a.τ y, ha.comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c ha
  exact continuous_const.compMeasurePreservingLp hc (fun y => a.preserving y) (by norm_num)

#print axioms continuous_koopman

end KiwiLean.R403.Transfer.Action
