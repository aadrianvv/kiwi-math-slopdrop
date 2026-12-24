import KiwiLean.R418.CellularLabelled
import KiwiLean.R418.CellularSetRate

/-! Unconditional both-rate exact subclass of Cameron: on an original infinite hereditary
cellular action, both limits *and their precise values* follow without invoking the classification
of oligomorphic groups or any hypotheses about the unknown limits. Independent of anchored patches. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*}

/-- No oligomorphy hypotheses supplied in addition to the concrete structural construction:
both full actual profiles are finite in each degree and converge at the sharp roots 0 and 1. -/
theorem cameron_limits_on_cellular [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  ⟨fun n=>⟨(cellular_labelled_entire C).1 n,DecorationGraph.cellular_finite_set_orbits C n⟩,
   cellular_tuple_root_limit C,DecorationGraph.cellular_set_root_limit C⟩

#print axioms cameron_limits_on_cellular
end KiwiLean.R418
