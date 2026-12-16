import KiwiLean.R549.FiniteCounting
import KiwiLean.R549.Rigidity

/-!
# R549 local witnesses meet the residual edge count

This module only transports the graph witnesses to the exact
`internalEdgeCount (boundary G S)` term. It does not derive counting
or envelope inequalities.
-/

set_option autoImplicit false

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- Positivity of the existing induced edge count is exactly the presence of
one edge, stated on the ambient vertex type. -/
theorem internalEdgeCount_pos_iff_adj_in (A : Finset V) :
    0 < internalEdgeCount G A ↔ ∃ a ∈ A, ∃ b ∈ A, G.Adj a b := by
  rw [internalEdgeCount, Finset.card_pos, SimpleGraph.edgeFinset_nonempty,
    SimpleGraph.ne_bot_iff_exists_adj]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, edge⟩
    exact ⟨a, ha, b, hb, edge⟩
  · rintro ⟨a, ha, b, hb, edge⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, edge⟩

omit [DecidableEq V] in
private theorem mem_boundary_singleton_iff {a v : V} :
    a ∈ boundary G {v} ↔ G.Adj v a := by
  rw [mem_boundary]
  simp

private theorem mem_boundary_pair_iff {a u v : V} :
    a ∈ boundary G {u, v} ↔ G.Adj u a ∨ G.Adj v a := by
  rw [mem_boundary]
  simp

omit [DecidableEq V] in
/-- A triangle gives the exact positive singleton-boundary edge term in
the residual strictness step, and conversely. -/
theorem triangleWitness_iff_boundary_singleton_edge :
    TriangleWitness G ↔ ∃ v : V, 0 < internalEdgeCount G (boundary G {v}) := by
  constructor
  · rintro ⟨v, a, b, va, vb, edge⟩
    exact ⟨v, (internalEdgeCount_pos_iff_adj_in G _).mpr
      ⟨a, (mem_boundary_singleton_iff G).mpr va, b, (mem_boundary_singleton_iff G).mpr vb, edge⟩⟩
  · rintro ⟨v, positive⟩
    obtain ⟨a, ha, b, hb, edge⟩ := (internalEdgeCount_pos_iff_adj_in G _).mp positive
    exact ⟨v, a, b, (mem_boundary_singleton_iff G).mp ha, (mem_boundary_singleton_iff G).mp hb, edge⟩

/-- A pair witness gives the exact positive size-two boundary edge term,
without assuming triangle-freeness. -/
theorem neighborhoodPairWitness_iff_boundary_pair_edge :
    NeighborhoodPairWitness G ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ 0 < internalEdgeCount G (boundary G {u, v}) := by
  constructor
  · rintro ⟨u, v, a, b, distinct, independent, ha, hb, edge⟩
    exact ⟨u, v, distinct, independent, (internalEdgeCount_pos_iff_adj_in G _).mpr
      ⟨a, (mem_boundary_pair_iff G).mpr ha, b, (mem_boundary_pair_iff G).mpr hb, edge⟩⟩
  · rintro ⟨u, v, distinct, independent, positive⟩
    obtain ⟨a, ha, b, hb, edge⟩ := (internalEdgeCount_pos_iff_adj_in G _).mp positive
    exact ⟨u, v, a, b, distinct, independent, (mem_boundary_pair_iff G).mp ha,
      (mem_boundary_pair_iff G).mp hb, edge⟩

/-- The exposed set from a pair witness is independent and really has cardinality two. -/
theorem neighborhoodPairWitness_exists_exposed_pair (witness : NeighborhoodPairWitness G) :
    ∃ S : Finset V, S.card = 2 ∧ G.IsIndepSet (S : Set V) ∧
      0 < internalEdgeCount G (boundary G S) := by
  obtain ⟨u, v, distinct, nonadjacent, positive⟩ :=
    (neighborhoodPairWitness_iff_boundary_pair_edge G).mp witness
  refine ⟨{u, v}, by simp [distinct], ?_, positive⟩
  intro a ha b hb different
  have ain : a = u ∨ a = v := by simpa using ha
  have bin : b = u ∨ b = v := by simpa using hb
  rcases ain with rfl | rfl <;> rcases bin with rfl | rfl
  · exact (different rfl).elim
  · exact nonadjacent
  · exact fun edge => nonadjacent edge.symm
  · exact (different rfl).elim

#print axioms triangleWitness_iff_boundary_singleton_edge
#print axioms neighborhoodPairWitness_iff_boundary_pair_edge
#print axioms neighborhoodPairWitness_exists_exposed_pair

end KiwiLean.R549
