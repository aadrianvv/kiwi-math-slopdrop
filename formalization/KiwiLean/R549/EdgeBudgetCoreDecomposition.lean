import KiwiLean.R549.EdgeBudgetRealization

/-!
# R549 edge-budget companion: the nonisolated core and isolates

If every nonisolated vertex has degree `d`, the support subgraph really
is `d`-regular. At exactly `k*d^2` edges its order is `2*k*d`, and the
whole graph is isomorphic to that induced core plus an edgeless graph.
The ordinary generating polynomial factors accordingly.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The actual finite support, written via the decidable degree test. -/
def nonisolatedVertices : Finset V :=
  univ.filter (fun v => 0 < G.degree v)

omit [DecidableEq V] in
@[simp] theorem mem_nonisolatedVertices {v : V} :
    v ∈ nonisolatedVertices G ↔ 0 < G.degree v := by
  simp [nonisolatedVertices]

omit [DecidableEq V] in
theorem nonisolatedVertices_coe :
    (nonisolatedVertices G : Set V) = G.support := by
  ext v
  exact (mem_nonisolatedVertices G).trans (G.degree_pos_iff_mem_support v)

/-- The induced graph on the positive-degree vertices. -/
abbrev nonisolatedCore : SimpleGraph (nonisolatedVertices G : Set V) :=
  G.induce (nonisolatedVertices G : Set V)

/-- The graph can be split literally as that induced graph and the
isolated vertices, without any regularity assumption. -/
noncomputable def nonisolatedCore_sum_isolates_iso :
    (nonisolatedCore G).sum (⊥ : SimpleGraph {v : V // v ∉ nonisolatedVertices G}) ≃g G where
  toEquiv := Equiv.sumCompl (fun v => v ∈ nonisolatedVertices G)
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · rfl
    · constructor
      · intro adjacent
        rw [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at adjacent
        exact (v.property
          ((mem_nonisolatedVertices G).mpr ((G.degree_pos_iff_exists_adj v).mpr ⟨u, adjacent.symm⟩))).elim
      · intro adjacent
        exact (SimpleGraph.not_adj_sum_inl_inr u v adjacent).elim
    · constructor
      · intro adjacent
        rw [Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl] at adjacent
        exact (u.property
          ((mem_nonisolatedVertices G).mpr ((G.degree_pos_iff_exists_adj u).mpr ⟨v, adjacent⟩))).elim
      · intro adjacent
        exact (SimpleGraph.not_adj_sum_inl_inr v u adjacent.symm).elim
    · change G.Adj (u : V) (v : V) ↔ False
      exact ⟨fun adjacent => u.property
        ((mem_nonisolatedVertices G).mpr ((G.degree_pos_iff_exists_adj u).mpr ⟨v, adjacent⟩)), False.elim⟩

theorem nonisolatedCore_regular {d : ℕ}
    (allPositiveDegree : ∀ v, 0 < G.degree v → G.degree v = d) :
    (nonisolatedCore G).IsRegularOfDegree d := by
  intro v
  have fullSupport : G.support ⊆ (nonisolatedVertices G : Set V) := by
    rw [nonisolatedVertices_coe G]
  have inherited := (SimpleGraph.degree_induce_of_support_subset fullSupport v).trans
    (allPositiveDegree v ((mem_nonisolatedVertices G).mp v.property))
  exact (congrArg (fun F =>
    @SimpleGraph.degree (nonisolatedVertices G : Set V) (nonisolatedCore G) v F)
      (Subsingleton.elim _ _)).trans inherited

omit [DecidableEq V] in
theorem nonisolatedCore_card_of_square_edges {k d : ℕ} (dPositive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (allPositiveDegree : ∀ v, 0 < G.degree v → G.degree v = d) :
    Fintype.card (nonisolatedVertices G : Set V) = 2 * k * d := by
  have same :
      ∑ v ∈ nonisolatedVertices G, G.degree v = ∑ v : V, G.degree v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ notMem
    have nonpositive : ¬ 0 < G.degree v := fun h => notMem ((mem_nonisolatedVertices G).mpr h)
    omega
  have sumSupport :
      ∑ v ∈ nonisolatedVertices G, G.degree v = (nonisolatedVertices G).card * d :=
    Finset.sum_const_nat (fun v h => allPositiveDegree v ((mem_nonisolatedVertices G).mp h))
  have total := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [← same, sumSupport, edges] at total
  have cardCore : Fintype.card (nonisolatedVertices G : Set V) = (nonisolatedVertices G).card :=
    (congrArg (fun F => @Fintype.card (nonisolatedVertices G : Set V) F)
      (Subsingleton.elim _ _)).trans (Fintype.card_coe _)
  rw [cardCore]
  apply Nat.eq_of_mul_eq_mul_left dPositive
  calc
    d * (nonisolatedVertices G).card = (nonisolatedVertices G).card * d := Nat.mul_comm _ _
    _ = _ := total.trans (by ring)

theorem isolatedVertices_card (k d : ℕ) (dPositive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (allPositiveDegree : ∀ v, 0 < G.degree v → G.degree v = d) :
    Fintype.card {v : V // v ∉ nonisolatedVertices G} = Fintype.card V - 2 * k * d := by
  have sumCard := Fintype.card_congr (nonisolatedCore_sum_isolates_iso G).toEquiv
  rw [Fintype.card_sum, nonisolatedCore_card_of_square_edges G dPositive edges allPositiveDegree] at sumCard
  omega


/-- The whole graph's actual independence polynomial is the core's
polynomial times one factor `1+X` per isolated vertex. -/
theorem subsetIndependencePoly_factor_nonisolatedCore :
    subsetIndependencePoly G univ =
      (1 + X) ^ Fintype.card {v : V // v ∉ nonisolatedVertices G} *
        subsetIndependencePoly (nonisolatedCore G) univ := by
  let e := nonisolatedCore_sum_isolates_iso G
  have whole : univ.map e.toEmbedding.toEmbedding = univ := by
    ext v
    exact ⟨fun _ => Finset.mem_univ _, fun _ =>
      Finset.mem_map.mpr ⟨e.symm v, Finset.mem_univ _, e.apply_symm_apply v⟩⟩
  have changeGraph := subsetIndependencePoly_map_graphEmbedding _ _ e.toEmbedding univ
  rw [whole, subsetIndependencePoly_sum_graphs, subsetIndependencePoly_empty_graph,
    Finset.card_univ, mul_comm] at changeGraph
  exact changeGraph

/-- Exact reduction of regular-or-isolated square-budget graphs to the
regular equality theorem on their actual nonisolated core. -/
theorem squareBudget_core_factorization {k d : ℕ} (dPositive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (allPositiveDegree : ∀ v, 0 < G.degree v → G.degree v = d) :
    (nonisolatedCore G).IsRegularOfDegree d ∧
    Fintype.card (nonisolatedVertices G : Set V) = 2 * k * d ∧
    subsetIndependencePoly G univ =
      (1 + X) ^ (Fintype.card V - 2 * k * d) *
      subsetIndependencePoly (nonisolatedCore G) univ := by
  refine ⟨nonisolatedCore_regular G allPositiveDegree,
    nonisolatedCore_card_of_square_edges G dPositive edges allPositiveDegree, ?_⟩
  rw [subsetIndependencePoly_factor_nonisolatedCore,
    isolatedVertices_card G k d dPositive edges allPositiveDegree]

#print axioms nonisolatedCore_sum_isolates_iso
#print axioms squareBudget_core_factorization

end KiwiLean.R549
