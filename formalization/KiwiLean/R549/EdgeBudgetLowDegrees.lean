import KiwiLean.R549.EdgeBudgetRealization
import KiwiLean.R549.ExceptionalTwoRegular

/-!
# R549 edge-budget companion: the first three coefficients

The zeroth and first coefficients only see the vertex order. The
second sees exactly the edge count. We compare to the actual block
and isolate realization rather than expanding the reference power.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every pair of distinct vertices is either independent or an edge. -/
theorem twice_independentSetCount_two_with_edges :
    2 * independentSetCount G 2 + 2 * G.edgeFinset.card + Fintype.card V =
      Fintype.card V * Fintype.card V := by
  have geometry (v : V) : residualDegree G ∅ v = G.degree v := by
    simp only [residualDegree, residual_empty, degreeIn_univ]
  have count := two_extension_ledger G ∅
  simp only [residual_empty, Finset.card_univ, geometry,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at count
  exact count

theorem squareBudget_low_degrees_eq_reference {k d t : ℕ} (positive : 0 < d)
    (enough : 2 * k * d ≤ Fintype.card V) (small : t ≤ 1) :
    (independentSetCount G t : ℚ) = (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  obtain ⟨order, _, count⟩ := squareBudgetGraph_attains k d positive enough
  rw [show (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t =
    (independentSetCount (squareBudgetGraph k d (Fintype.card V - 2 * k * d)) t : ℚ) from
    by simpa only [u, block] using (count t).symm]
  have cases : t = 0 ∨ t = 1 := by omega
  rcases cases with rfl | rfl
  · simp
  · simp [order]

theorem squareBudget_two_eq_reference_iff_edges {k d : ℕ} (positive : 0 < d)
    (enough : 2 * k * d ≤ Fintype.card V) :
    (independentSetCount G 2 : ℚ) = (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff 2 ↔
      G.edgeFinset.card = k * d ^ 2 := by
  let q := Fintype.card V - 2 * k * d
  let model := squareBudgetGraph k d q
  obtain ⟨order, _, count⟩ := squareBudgetGraph_attains k d positive enough
  rw [show (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff 2 =
    (independentSetCount model 2 : ℚ) from by simpa only [u, block] using (count 2).symm]
  have actualCount := twice_independentSetCount_two_with_edges G
  have modelCount := twice_independentSetCount_two_with_edges model
  change Fintype.card ((Fin k × (Fin d ⊕ Fin d)) ⊕ Fin q) = Fintype.card V at order
  rw [order] at modelCount
  have modelEdges : model.edgeFinset.card = k * d ^ 2 := squareBudgetGraph_card_edges k d q
  rw [modelEdges] at modelCount
  constructor
  · intro equality
    have same : independentSetCount G 2 = independentSetCount model 2 := by exact_mod_cast equality
    omega
  · intro equality
    have same : independentSetCount G 2 = independentSetCount model 2 := by omega
    exact_mod_cast same

#print axioms squareBudget_low_degrees_eq_reference
#print axioms squareBudget_two_eq_reference_iff_edges

end KiwiLean.R549
