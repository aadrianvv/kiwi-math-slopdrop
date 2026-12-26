import KiwiLean.R404.Dec26OrdinaryClosedWeakSpace
import KiwiLean.R404.Dec26OrdinaryBoundedMetric
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.UniformSpace.Closeds

/-! No assumption that the *ambient* space of all closed sets of
curves is separable. Probability convergence through the closed
Hausdorff inclusion reflects to all actual compact families, including empty ones,
including when they are jointly recorded with a second coordinate. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryWeakSpace
open TopologicalSpace Topology Set Filter MeasureTheory
open scoped ENNReal Topology
variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
local instance compactEMetric : MetricSpace (Compacts Z) := OrdinaryBoundedMetric.clippedMetric (Compacts Z)
variable [MeasurableSpace (Compacts Z)] [BorelSpace (Compacts Z)]
    [MeasurableSpace (Closeds Z)] [BorelSpace (Closeds Z)]

theorem weak_on_all_compact_families {p : ℕ → ProbabilityMeasure (Compacts Z)}
    {q : ProbabilityMeasure (Closeds Z)}
    (conv : Tendsto (fun n => (p n).map Compacts.toCloseds) atTop (𝓝 q)) :
    ∃ r : ProbabilityMeasure (Compacts Z), r.map Compacts.toCloseds=q ∧ Tendsto p atTop (𝓝 r) :=
  represented_limit Compacts.isClosedEmbedding_toCloseds conv

omit [MeasurableSpace (Compacts Z)] [BorelSpace (Compacts Z)]
    [MeasurableSpace (Closeds Z)] [BorelSpace (Closeds Z)] in
theorem weak_joint_all_compact_families {Y : Type*} [MetricSpace Y]
    [MeasurableSpace ((Compacts Z) × Y)] [BorelSpace ((Compacts Z) × Y)]
    [MeasurableSpace ((Closeds Z) × Y)] [BorelSpace ((Closeds Z) × Y)]
    {p : ℕ → ProbabilityMeasure (Compacts Z × Y)} {q : ProbabilityMeasure (Closeds Z × Y)}
    (conv : Tendsto (fun n => (p n).map (Prod.map Compacts.toCloseds id)) atTop (𝓝 q)) :
    ∃ r : ProbabilityMeasure (Compacts Z × Y), r.map (Prod.map Compacts.toCloseds id)=q ∧
      Tendsto p atTop (𝓝 r) :=
  represented_limit (Compacts.isClosedEmbedding_toCloseds.prodMap IsClosedEmbedding.id) conv

#print axioms weak_on_all_compact_families
#print axioms weak_joint_all_compact_families
end KiwiLean.R404.OrdinaryWeakSpace
end
