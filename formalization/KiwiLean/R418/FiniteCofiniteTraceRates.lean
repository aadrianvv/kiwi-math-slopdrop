import KiwiLean.R418.StronglyMinimalTraceRates
import KiwiLean.R418.StronglyMinimalCanonical

/-! Literal first-order unary-definability formulation, without an orbit-geometry hypothesis. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset Filter
open scoped NNReal ENNReal Topology
universe u
variable {α:Type u}

/-- The premise now mentions only the literal finite/cofinite property of actual
first-order unary definable sets, with every finite tuple of parameters allowed. -/
theorem finite_cofinite_unary_dichotomy [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (unary:FiniteCofiniteUnary G) :
    (Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1)) ∨
    (Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 ⊤) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 ⊤)) :=
  strongly_minimal_cameron_dichotomy G oligo (oneGenericOrbit_of_unary G oligo unary)

#print axioms finite_cofinite_unary_dichotomy
end KiwiLean.R418.StronglyMinimalAction
