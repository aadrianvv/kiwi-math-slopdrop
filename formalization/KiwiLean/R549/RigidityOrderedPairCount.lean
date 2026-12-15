import KiwiLean.R549.RigidityBoundary

/-!
# R549: the actual ordered neighborhood-pair edge sum

The ordered pairs of independent vertices are exactly the root's
two-step marked exposures. The order of the two marks is not removed:
each ordered pair contributes its neighborhood's edge count to L.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every ordered pair of distinct nonadjacent vertices, expressed as
the first exposed vertex followed by one of its residual vertices. -/
def orderedIndependentVertexPairs : Finset (Σ _ : V, V) :=
  univ.sigma fun v => residual G {v}

@[simp] theorem mem_orderedIndependentVertexPairs {v w : V} :
    ⟨v, w⟩ ∈ orderedIndependentVertexPairs G ↔ v ≠ w ∧ ¬ G.Adj v w := by
  simp only [orderedIndependentVertexPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
    mem_residual, Finset.mem_singleton, forall_eq]
  exact ⟨fun h => ⟨fun eq => h.1 eq.symm, h.2⟩, fun h => ⟨fun eq => h.1 eq.symm, h.2⟩⟩

/-- The \(L\) of R549's rigidity companion. -/
def orderedPairBoundaryEdgeSum : ℕ :=
  ∑ p ∈ orderedIndependentVertexPairs G, internalEdgeCount G (boundary G {p.1, p.2})

/-- The exact sum of the boundary edge budgets on the two-step exposure tree. -/
theorem orderedPairBoundaryEdgeSum_eq_exposureSum :
    orderedPairBoundaryEdgeSum G =
      ∑ v : V, ∑ w ∈ residual G {v}, internalEdgeCount G (boundary G (insert w {v})) := by
  unfold orderedPairBoundaryEdgeSum orderedIndependentVertexPairs
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.pair_comm v w]

/-- Positive \(L\) is exactly the local pair witness from the graph bridge. -/
theorem orderedPairBoundaryEdgeSum_pos_iff :
    0 < orderedPairBoundaryEdgeSum G ↔ NeighborhoodPairWitness G := by
  rw [neighborhoodPairWitness_iff_boundary_pair_edge G, orderedPairBoundaryEdgeSum,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨⟨v, w⟩, hw, positive⟩
    obtain ⟨different, independent⟩ := (mem_orderedIndependentVertexPairs G).mp hw
    exact ⟨v, w, different, independent, positive⟩
  · rintro ⟨v, w, different, independent, positive⟩
    exact ⟨⟨v, w⟩, (mem_orderedIndependentVertexPairs G).mpr ⟨different, independent⟩, positive⟩

#print axioms orderedPairBoundaryEdgeSum_eq_exposureSum
#print axioms orderedPairBoundaryEdgeSum_pos_iff

end KiwiLean.R549
