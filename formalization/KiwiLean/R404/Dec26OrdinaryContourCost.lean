import KiwiLean.R404.Dec26OrdinaryLoopReversalMetric
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! No assumption that the parametrized and setwise *minimizers* agree.
For every single selected circuit, the Hausdorff error of its trace is
bounded by its parametrized error, even if its infimum is not attained. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryLoopMetric
open Set Metric
open scoped ENNReal
variable {T Y : Type*} [PseudoEMetricSpace Y]

theorem trace_cost_le (A B : Curve T Y) (F G : Set Y)
    (a : ∀ f ∈ A, Set.range f = F) (b : ∀ g ∈ B, Set.range g = G) :
    hausdorffEDist F G ≤ curveCost A B := by
  apply le_iInf; intro f
  apply le_iInf; intro hf
  apply le_iInf; intro g
  apply le_iInf; intro hg
  rw [←a f hf,←b g hg]
  apply hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨t,rfl⟩
    exact ⟨g t,mem_range_self t,le_iSup (fun t => edist (f t) (g t)) t⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨f t,mem_range_self t,(edist_comm (g t) (f t)).le.trans (le_iSup (fun t => edist (f t) (g t)) t)⟩

#print axioms trace_cost_le
end KiwiLean.R404.OrdinaryLoopMetric
end

