import KiwiLean.R549.RigidityOrderedPairCount
import KiwiLean.R549.RigidityQuantitative
import KiwiLean.R549.RigidityTriangleCount

/-!
# R549: the explicit second- and third-derivative deficit constants

The quantitative transport is stated in terms of actual edge counts
at marked exposure states. These two lemmas identify exactly the
manuscript's coefficients `6T/d` and `2L/d` using the count
identities; no new estimate or added hypothesis is used.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every triangle is counted three times among singleton boundary
edges; twice this edge sum gives exactly the \(6\mathcal T/d\) budget. -/
theorem root_deficit_second_ge_triangle_count {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    (largeOrder : d + 3 ≤ Fintype.card V / 2) :
    let M := Fintype.card V / 2
    CoeffLE ((6 * ((G.cliqueFinset 3).card : ℚ) / (d : ℚ)) • (u ^ (M - 2) - u ^ (M - 2 - d)))
      (derivative (derivative (rootIndependenceDeficit G d))) := by
  dsimp only
  have raw := root_deficit_second_ge_singleton_boundary_sum G positive regular divisible largeOrder
  change CoeffLE ((2 * (singletonBoundaryEdgeSum G : ℚ) / (d : ℚ)) • _) _ at raw
  have scale : 2 * (singletonBoundaryEdgeSum G : ℚ) / (d : ℚ) =
      6 * ((G.cliqueFinset 3).card : ℚ) / (d : ℚ) := by
    rw [singletonBoundaryEdgeSum_eq_three_triangles]
    push_cast
    ring
  simpa only [scale] using raw

/-- The two-step marked budget is exactly the ordered independent-pair
sum \(L\), so its coefficient is \(2L/d\), with no unordered-pair factor. -/
theorem root_deficit_third_ge_ordered_pair_edge_sum {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    (largeOrder : d + 3 ≤ Fintype.card V / 2) :
    let M := Fintype.card V / 2
    CoeffLE ((2 * (orderedPairBoundaryEdgeSum G : ℚ) / (d : ℚ)) • (u ^ (M - 3) - u ^ (M - 3 - d)))
      (derivative (derivative (derivative (rootIndependenceDeficit G d)))) := by
  simpa only [orderedPairBoundaryEdgeSum_eq_exposureSum] using
    root_deficit_third_ge_ordered_pair_boundary_sum G positive regular divisible largeOrder

#print axioms root_deficit_second_ge_triangle_count
#print axioms root_deficit_third_ge_ordered_pair_edge_sum

end KiwiLean.R549
