import KiwiLean.R549.EdgeBudgetEndpointUpper
import KiwiLean.R549.EdgeBudgetEndpointRealization

/-!
# R549 edge-budget companion: the exact arbitrary-budget endpoint

The saturated-cover upper count and the cyclic lower construction
have independently proved their directions. Applying the upper count
to the actual construction gives equality, with the original vertex
order and edge budget.
-/

set_option autoImplicit false

namespace KiwiLean.R549

/-- The specified endpoint graph attains precisely \(2^{\lfloor a/d\rfloor}\)
independent sets of size \(n-a\), at the original order and edge count.
Together with `edge_budget_endpoint_upper_bound` this is the exact
maximum among all admissible simple graphs. -/
theorem cyclicBudgetEndpointGraph_attains {n a d : ℕ}
    (dPositive : 0 < d) (aEnough : d ≤ a) (nEnough : 2 * a ≤ n) :
    Fintype.card (cyclicEndpointVertexType n a d) = n ∧
      (cyclicBudgetEndpointGraph n a d).edgeFinset.card = d * a ∧
      EdgeBudgetHypotheses (cyclicBudgetEndpointGraph n a d) d a ∧
      independentSetCount (cyclicBudgetEndpointGraph n a d) (n - a) = 2 ^ (a / d) := by
  obtain ⟨order, edges, budget, lower⟩ :=
    cyclicBudgetEndpointGraph_lower_realization dPositive aEnough nEnough
  have upper := edge_budget_endpoint_upper_bound (cyclicBudgetEndpointGraph n a d) budget
  rw [order] at upper
  exact ⟨order, edges, budget, le_antisymm upper lower⟩

#print axioms cyclicBudgetEndpointGraph_attains

end KiwiLean.R549
