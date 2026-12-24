import KiwiLean.R418.RelativeDecorationSeries
import KiwiLean.R418.OrdinaryRadiiSetRate
import KiwiLean.R418.OrdinaryRadiiLabelled

/-! Sharp genuine rates and oligomorphy for every finite-height action assembled from
real supported local groups and symmetric/recognized shells, even in the absence of
any specified global wreath lift. No assumption on either numerical sequence. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*}

theorem omega_partitioned_exact_rates [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (P : OmegaPartitionedAction G) :
    (∀n,Finite (TupleOrbits G α n)) ∧ (∀n,Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  ⟨(entire_tuple_of_ordinary_radii P.hasOrdinaryRadii).1,set_levels_finite_of_ordinary_radii P.hasOrdinaryRadii,
   tuple_root_limit_of_ordinary_radii P.hasOrdinaryRadii,set_root_limit_of_ordinary_radii P.hasOrdinaryRadii⟩

#print axioms omega_partitioned_exact_rates
end KiwiLean.R418
