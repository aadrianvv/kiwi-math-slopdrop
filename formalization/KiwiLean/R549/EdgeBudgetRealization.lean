import KiwiLean.R549.EdgeBudgetGraph
import KiwiLean.R549.RigidityLowDegrees
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Preimage

/-!
# R549 edge-budget companion: the sharp square-budget construction

Adjoin isolated vertices to the canonical graph of complete
bipartite components. The disjoint-sum polynomial product is proved
for actual independent subsets, and handshaking checks the exact
edge budget. Here no upper-bound theorem for irregular graphs is
presupposed.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

section SumGraphs

variable {V W : Type*}
variable (G : SimpleGraph V) (H : SimpleGraph W)

instance sumGraphDecidableAdj [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.sum H).Adj
  | .inl a, .inl b => ‹DecidableRel G.Adj› a b
  | .inr a, .inr b => ‹DecidableRel H.Adj› a b
  | .inl a, .inr b => isFalse (SimpleGraph.not_adj_sum_inl_inr a b)
  | .inr b, .inl a => isFalse (fun edge => SimpleGraph.not_adj_sum_inl_inr a b edge.symm)

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
private lemma independent_map_graphEmbedding (e : G ↪g H) (A : Finset V) :
    H.IsIndepSet ((A.map e.toEmbedding : Finset W) : Set W) ↔ G.IsIndepSet (A : Set V) := by
  rw [independent_iff_noAdj, independent_iff_noAdj]
  constructor
  · intro independent a ha b hb edge
    exact independent (e a) (Finset.mem_map_of_mem e.toEmbedding ha)
      (e b) (Finset.mem_map_of_mem e.toEmbedding hb) (e.toHom.map_adj edge)
  · intro independent a ha b hb edge
    obtain ⟨a, aIn, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b, bIn, rfl⟩ := Finset.mem_map.mp hb
    exact independent a aIn b bIn (e.map_adj_iff.mp edge)

/-- Relabeling an induced graph leaves the independent-subset polynomial
unchanged. This is the weight-preserving Finset.map bijection. -/
theorem subsetIndependencePoly_map_graphEmbedding [DecidableEq V] [DecidableEq W]
    (e : G ↪g H) (A : Finset V) :
    subsetIndependencePoly H (A.map e.toEmbedding) = subsetIndependencePoly G A := by
  change (∑ T ∈ (A.map e.toEmbedding).powerset.filter (fun T : Finset W => H.IsIndepSet (T : Set W)),
      (X : ℚ[X]) ^ T.card) =
    ∑ S ∈ A.powerset.filter (fun S : Finset V => G.IsIndepSet (S : Set V)), (X : ℚ[X]) ^ S.card
  symm
  refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro S h
    rw [Finset.mem_filter, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.map_subset_map.mpr h.1, (independent_map_graphEmbedding G H e S).mpr h.2⟩
  · intro A₁ _ A₂ _ same
    exact Finset.map_injective _ same
  · intro T h
    rw [Finset.mem_filter, Finset.mem_powerset] at h
    obtain ⟨S, sub, rfl⟩ := Finset.subset_map_iff.mp h.1
    exact ⟨S, (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,
      (independent_map_graphEmbedding G H e S).mp h.2⟩), rfl⟩
  · intro S _
    rw [Finset.card_map]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The polynomial of the actual disjoint sum of two finite graphs is
the product. The atom maps retain every graph adjacency. -/
theorem subsetIndependencePoly_sum_graphs :
    subsetIndependencePoly (G.sum H) univ =
      subsetIndependencePoly G univ * subsetIndependencePoly H univ := by
  let L : Finset (V ⊕ W) := (univ : Finset V).map Function.Embedding.inl
  let R : Finset (V ⊕ W) := (univ : Finset W).map Function.Embedding.inr
  have split : L ∪ R = univ := by
    ext x
    cases x <;> simp [L, R]
  have disjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hL hR
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hL
    simp [R] at hR
  have noCross : ∀ a ∈ L, ∀ b ∈ R, ¬ (G.sum H).Adj a b := by
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hb
    exact SimpleGraph.not_adj_sum_inl_inr u v
  have product := subsetIndependencePoly_union (G.sum H) disjoint noCross
  rw [split] at product
  change _ = subsetIndependencePoly (G.sum H)
    ((univ : Finset V).map (SimpleGraph.Embedding.sumInl (G := G) (H := H)).toEmbedding) *
    subsetIndependencePoly (G.sum H)
      ((univ : Finset W).map (SimpleGraph.Embedding.sumInr (G := G) (H := H)).toEmbedding) at product
  rwa [subsetIndependencePoly_map_graphEmbedding, subsetIndependencePoly_map_graphEmbedding] at product

theorem degree_sum_graph_inl (v : V) : (G.sum H).degree (Sum.inl v) = G.degree v := by
  have neighbors : (G.sum H).neighborFinset (Sum.inl v) =
      (G.neighborFinset v).map (Function.Embedding.inl : V ↪ V ⊕ W) := by
    ext w
    cases w <;> simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

theorem degree_sum_graph_inr (w : W) : (G.sum H).degree (Sum.inr w) = H.degree w := by
  have neighbors : (G.sum H).neighborFinset (Sum.inr w) =
      (H.neighborFinset w).map (Function.Embedding.inr : W ↪ V ⊕ W) := by
    ext v
    cases v <;> simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]

omit [DecidableEq V] [DecidableEq W] in
theorem edgeCount_sum_graphs :
    (G.sum H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  have edgeEquiv : (G.sum H).edgeSet ≃ G.edgeSet ⊕ H.edgeSet := SimpleGraph.edgeSetSumEquiv
  simpa only [Fintype.card_sum, SimpleGraph.card_edgeSet] using Fintype.card_congr edgeEquiv

end SumGraphs

/-- All subsets of an edgeless graph are independent. -/
theorem subsetIndependencePoly_empty_graph {V : Type*} [DecidableEq V] (A : Finset V) :
    subsetIndependencePoly (⊥ : SimpleGraph V) A = (1 + X) ^ A.card := by
  change (∑ T ∈ A.powerset.filter (fun T : Finset V => (⊥ : SimpleGraph V).IsIndepSet (T : Set V)),
    (X : ℚ[X]) ^ T.card) = _
  have allIndep : A.powerset.filter (fun T : Finset V => (⊥ : SimpleGraph V).IsIndepSet (T : Set V)) =
      A.powerset := by
    have independent (T : Finset V) : (⊥ : SimpleGraph V).IsIndepSet (T : Set V) :=
      (independent_iff_noAdj _).mpr (by simp)
    ext T
    simp only [Finset.mem_filter, independent, and_true]
  rw [allIndep]
  simpa only [Finset.prod_const, one_pow, mul_one, add_comm X 1] using
    (Finset.prod_add (fun _ : V => (X : ℚ[X])) (fun _ => 1) A).symm

private lemma degree_fintype_irrel {V : Type*} (G : SimpleGraph V) (v : V)
    (F F' : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v F = @SimpleGraph.degree V G v F' :=
  congrArg (fun X => @SimpleGraph.degree V G v X) (Subsingleton.elim F F')

/-- The actual graph with `k` disjoint complete bipartite components
and `q` isolated vertices. -/
abbrev squareBudgetGraph (k d q : ℕ) : SimpleGraph ((Fin k × (Fin d ⊕ Fin d)) ⊕ Fin q) :=
  (completeBalancedBlockFamily k d).sum (⊥ : SimpleGraph (Fin q))

/-- The graph has exactly \(2kd+q\) vertices. -/
theorem squareBudgetGraph_card_vertices (k d q : ℕ) :
    Fintype.card ((Fin k × (Fin d ⊕ Fin d)) ⊕ Fin q) = 2 * k * d + q := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The actual labeled block family uses exactly \(kd^2\) edges. -/
theorem completeBalancedBlockFamily_edge_count (k d : ℕ) :
    (completeBalancedBlockFamily k d).edgeFinset.card = k * d ^ 2 := by
  let G := completeBalancedBlockFamily k d
  have degrees := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have total : (∑ v : Fin k × (Fin d ⊕ Fin d), G.degree v) = 2 * (k * d ^ 2) := by
    calc
      _ = ∑ _v : Fin k × (Fin d ⊕ Fin d), d :=
        Finset.sum_congr rfl fun v _ => (completeBalancedBlockFamily_regular k d).degree_eq v
      _ = Fintype.card (Fin k × (Fin d ⊕ Fin d)) * d := by
        rw [← Finset.card_univ]
        exact Finset.sum_const_nat (fun _ _ => rfl)
      _ = _ := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        ring
  rw [total] at degrees
  change G.edgeFinset.card = _
  omega

theorem squareBudgetGraph_card_edges (k d q : ℕ) :
    (squareBudgetGraph k d q).edgeFinset.card = k * d ^ 2 := by
  have emptyEdges (F : Fintype ((⊥ : SimpleGraph (Fin q)).edgeSet)) :
      (@SimpleGraph.edgeFinset (Fin q) ⊥ F).card = 0 :=
    Finset.card_eq_zero.mpr ((@SimpleGraph.edgeFinset_eq_empty (Fin q) ⊥ F).mpr rfl)
  unfold squareBudgetGraph
  rw [edgeCount_sum_graphs, completeBalancedBlockFamily_edge_count, emptyEdges _, add_zero]

theorem squareBudgetGraph_satisfies_edgeBudget (k d q : ℕ) (positive : 0 < d) :
    EdgeBudgetHypotheses (squareBudgetGraph k d q) d (k * d) := by
  refine ⟨positive, ?_, ?_⟩
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (v | w)
    · let F := (completeBalancedBlockFamily k d).sum (⊥ : SimpleGraph (Fin q))
      have natural := (degree_sum_graph_inl (completeBalancedBlockFamily k d) (⊥ : SimpleGraph (Fin q)) v).trans
        ((completeBalancedBlockFamily_regular k d).degree_eq v)
      exact ((degree_fintype_irrel F (Sum.inl v) _ _).trans natural).le
    · let F := (completeBalancedBlockFamily k d).sum (⊥ : SimpleGraph (Fin q))
      have natural := (degree_sum_graph_inr (completeBalancedBlockFamily k d) (⊥ : SimpleGraph (Fin q)) w).trans
        (SimpleGraph.bot_degree w)
      exact ((degree_fintype_irrel F (Sum.inr w) _ _).trans natural).le.trans (Nat.zero_le _)
  · rw [squareBudgetGraph_card_edges]
    ring_nf
    exact le_rfl

/-- Exact ordinary generating function of the square-budget extremizer. -/
theorem squareBudgetGraph_polynomial (k d q : ℕ) (positive : 0 < d) :
    subsetIndependencePoly (squareBudgetGraph k d q) univ =
      (1 + X) ^ q * ((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ k := by
  have order : Fintype.card (Fin k × (Fin d ⊕ Fin d)) = 2 * (d * k) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have count : Fintype.card (Fin k × (Fin d ⊕ Fin d)) / (2 * d) = k := by
    rw [order, ← Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  have poly := independencePoly_eq_reference_of_balancedBlocks (completeBalancedBlockFamily k d)
    positive (show d ∣ d * k from dvd_mul_right d k) order (completeBalancedBlockFamily_balanced k d)
  rw [count] at poly
  rw [subsetIndependencePoly_sum_graphs, poly, subsetIndependencePoly_empty_graph,
    Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Exact attainment on the original `n`-vertex domain: taking
`q=n-2kd` gives a graph with that order, the required edge budget,
and the exact count in every degree. -/
theorem squareBudgetGraph_attains {n : ℕ} (k d : ℕ) (positive : 0 < d) (enough : 2 * k * d ≤ n) :
    let q := n - 2 * k * d
    Fintype.card ((Fin k × (Fin d ⊕ Fin d)) ⊕ Fin q) = n ∧
    EdgeBudgetHypotheses (squareBudgetGraph k d q) d (k * d) ∧
    ∀ t, (independentSetCount (squareBudgetGraph k d q) t : ℚ) =
      ((1 + X) ^ q * ((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ k).coeff t := by
  dsimp only
  refine ⟨by rw [squareBudgetGraph_card_vertices, Nat.add_sub_of_le enough],
    squareBudgetGraph_satisfies_edgeBudget _ _ _ positive, ?_⟩
  intro t
  rw [← coeff_subsetIndependencePoly_univ, squareBudgetGraph_polynomial _ _ _ positive]

#print axioms squareBudgetGraph_card_edges
#print axioms squareBudgetGraph_polynomial
#print axioms squareBudgetGraph_attains

end KiwiLean.R549
