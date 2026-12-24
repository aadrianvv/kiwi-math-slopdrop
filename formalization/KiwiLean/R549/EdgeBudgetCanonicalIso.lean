import KiwiLean.R549.EdgeBudgetCoreDecomposition

/-!
# R549: a balanced block graph is the canonical labeled block union

Index the actual connected components by their quotient, identify
each component with `K_{d,d}`, and then reindex the quotient by its
cardinality. This assembles the actual component isomorphisms into
one graph isomorphism with the labeled block model.
-/

set_option autoImplicit false

namespace KiwiLean.R549

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma component_supp_eq_reachable (c : G.ConnectedComponent) {v : V}
    (representative : G.connectedComponentMk v = c) : c.supp = {w | G.Reachable v w} := by
  ext w
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← representative]
  exact ⟨fun h => (SimpleGraph.ConnectedComponent.exact h).symm,
    fun h => SimpleGraph.ConnectedComponent.sound h.symm⟩

private lemma component_sounds_like_block {d : ℕ} (dPositive : 0 < d) (blocks : BalancedBipartiteBlocks G d)
    (c : G.ConnectedComponent) :
    Nonempty (c.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  obtain ⟨v, h⟩ := c.exists_rep
  let changeVertices : c.toSimpleGraph ≃g G.induce {w | G.Reachable v w} :=
    { toEquiv := Equiv.subtypeEquivRight (Set.ext_iff.mp (component_supp_eq_reachable G c h))
      map_rel_iff' := by intro a b; rfl }
  obtain ⟨toBlock⟩ := everyComponentIso_of_balancedBlocks dPositive blocks v
  exact ⟨changeVertices.trans toBlock⟩

/-- A graph with balanced \(d+d\) components and order \(2kd\) is
isomorphic to the canonical graph of \(k\) separate blocks. -/
theorem balancedBlocks_iso_canonical_family {d k : ℕ} (dPositive : 0 < d)
    (blocks : BalancedBipartiteBlocks G d) (order : Fintype.card V = 2 * k * d) :
    Nonempty (G ≃g completeBalancedBlockFamily k d) := by
  classical
  let index := G.connectedComponentMk
  let _ : Finite G.ConnectedComponent := Finite.of_surjective index (fun c => c.exists_rep)
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let localIso (c : G.ConnectedComponent) :
      c.toSimpleGraph ≃g completeBipartiteGraph (Fin d) (Fin d) :=
    Classical.choice (component_sounds_like_block G dPositive blocks c)
  let ofFibre (c : G.ConnectedComponent) : {v : V // index v = c} ≃ c :=
    { toFun := fun v => ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mpr v.property⟩
      invFun := fun v => ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let coords : V ≃ G.ConnectedComponent × (Fin d ⊕ Fin d) :=
    (Equiv.sigmaFiberEquiv index).symm.trans <|
      (Equiv.sigmaCongrRight (fun c => (ofFibre c).trans (localIso c).toEquiv)).trans
        (Equiv.sigmaEquivProd _ _)
  have size := Fintype.card_congr coords
  simp only [order, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at size
  have copies : Fintype.card G.ConnectedComponent = k := by
    refine Nat.eq_of_mul_eq_mul_right (show 0 < d + d by omega) ?_
    exact size.symm.trans (by ring)
  let num : G.ConnectedComponent ≃ Fin k := Fintype.equivFinOfCardEq copies
  have localChange (v : V) {c : G.ConnectedComponent} (hv : index v = c) :
      localIso (index v) (ofFibre (index v) ⟨v, rfl⟩) =
        localIso c (ofFibre c ⟨v, hv⟩) := by
    cases hv
    rfl
  refine ⟨{ toEquiv := coords.trans (Equiv.prodCongr num (Equiv.refl _))
            map_rel_iff' := ?_ }⟩
  intro v w
  change (num (index v) = num (index w) ∧
    (completeBipartiteGraph (Fin d) (Fin d)).Adj
      (localIso (index v) (ofFibre (index v) ⟨v, rfl⟩))
      (localIso (index w) (ofFibre (index w) ⟨w, rfl⟩))) ↔ G.Adj v w
  constructor
  · rintro ⟨components, edge⟩
    have same := num.injective components
    rw [localChange w same.symm] at edge
    exact (localIso (index v)).map_adj_iff.mp edge
  · intro edge
    have same : index v = index w := SimpleGraph.ConnectedComponent.sound edge.reachable
    refine ⟨congrArg num same, ?_⟩
    rw [localChange w same.symm]
    exact (localIso (index v)).toHom.map_adj (show
      (index v).toSimpleGraph.Adj (ofFibre (index v) ⟨v, rfl⟩)
        (ofFibre (index v) ⟨w, same.symm⟩) from edge)


/-- The nonisolated balanced core and the explicit isolate count give
the literal square-budget graph, up to graph isomorphism. -/
theorem squareBudget_iso_of_balanced_core [DecidableEq V] {k d : ℕ} (dPositive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (allPositiveDegree : ∀ v, 0 < G.degree v → G.degree v = d)
    (balanced : BalancedBipartiteBlocks (nonisolatedCore G) d) :
    Nonempty (G ≃g squareBudgetGraph k d (Fintype.card V - 2 * k * d)) := by
  obtain ⟨coreIso⟩ := balancedBlocks_iso_canonical_family (nonisolatedCore G) dPositive balanced
    (nonisolatedCore_card_of_square_edges G dPositive edges allPositiveDegree)
  let isolateIso : (⊥ : SimpleGraph {v : V // v ∉ nonisolatedVertices G}) ≃g
      (⊥ : SimpleGraph (Fin (Fintype.card V - 2 * k * d))) :=
    { toEquiv := Fintype.equivFinOfCardEq (isolatedVertices_card G k d dPositive edges allPositiveDegree)
      map_rel_iff' := by simp }
  exact ⟨(nonisolatedCore_sum_isolates_iso G).symm.trans (coreIso.sumCongr isolateIso)⟩

/-- A graph isomorphism with the square-budget graph transfers all
actual independent-set counts, not merely one extremal value. -/
theorem squareBudget_eq_of_graphIso [DecidableEq V] {k d t : ℕ} (dPositive : 0 < d)
    (iso : G ≃g squareBudgetGraph k d (Fintype.card V - 2 * k * d)) :
    (independentSetCount G t : ℚ) =
      ((1 + Polynomial.X) ^ (Fintype.card V - 2 * k * d) *
        ((2 : Polynomial ℚ) * (1 + Polynomial.X) ^ d - 1) ^ k).coeff t := by
  have universes : univ.map iso.toEmbedding.toEmbedding = univ :=
    Finset.map_univ_of_surjective iso.toEquiv.surjective
  have tally := subsetIndependencePoly_map_graphEmbedding _ _ iso.toEmbedding univ
  rw [universes, squareBudgetGraph_polynomial _ _ _ dPositive] at tally
  rw [← coeff_subsetIndependencePoly_univ G, ← tally]

#print axioms squareBudget_iso_of_balanced_core
#print axioms squareBudget_eq_of_graphIso

#print axioms balancedBlocks_iso_canonical_family

end KiwiLean.R549
