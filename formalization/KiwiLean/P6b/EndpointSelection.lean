import KiwiLean.P6b.TwoPartProjection

/-! Exact fixed-codimension decompositions. Endpoint repetitions are
allowed among the selected edges: the union is padded to twice the
prescribed number of edges *inside* the given eligible set. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6b.TwoPart Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {k : ℕ}

theorem split_selection (S : Finset V) (hs : S.card = k) :
    ∃ e : Fin (Fintype.card V-k) ⊕ Fin k ≃ V,
      (∀ u, returned e u ∈ S) ∧ (∀ w, baseMap e w ∉ S) ∧
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        (G.comap (returned e)).edgeFinset.card = (G.induce (↑S : Set V)).edgeFinset.card := by
  let R : Fin k ≃ ↥S := (Finset.equivFinOfCardEq hs).symm
  let B := {x : V // x ∉ S}
  let e₀ : B ⊕ Fin k ≃ V :=
    (Equiv.sumCongr (Equiv.refl B) R).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S)))
  have hb : Fintype.card B = Fintype.card V-k := by
    have h := Fintype.card_congr e₀
    rw [Fintype.card_sum,Fintype.card_fin] at h
    omega
  let L : Fin (Fintype.card V-k) ≃ B := (Fintype.equivFinOfCardEq hb).symm
  let e := (Equiv.sumCongr L (Equiv.refl (Fin k))).trans e₀
  refine ⟨e,fun u ↦ (R u).property,fun w ↦ (L w).property,?_⟩
  intro G _
  let r : SimpleGraph.Iso (G.comap (returned e)) (G.induce (↑S : Set V)) :=
    SimpleGraph.Iso.comap R (G.induce (↑S : Set V))
  exact r.card_edgeFinset_eq

theorem bad_selection (A : Finset V) (ha : k ≤ A.card) :
    ∃ e : Fin (Fintype.card V-k) ⊕ Fin k ≃ V, ∀ u, returned e u ∈ A := by
  obtain ⟨S,hS,hk⟩ := exists_subset_card_eq ha
  obtain ⟨e,he,_,_⟩ := split_selection S hk
  exact ⟨e,fun u ↦ hS (he u)⟩

theorem endpoint_set_in (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hk : k ≤ (G.induce (↑A : Set V)).edgeFinset.card) (hn : 2*k ≤ A.card) :
    ∃ S ⊆ A, S.card = 2*k ∧ k ≤ (G.induce (↑S : Set V)).edgeFinset.card := by
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G)] at hk
  obtain ⟨F,hF,hk'⟩ := exists_subset_card_eq hk
  let T := F.biUnion Sym2.toFinset
  have ht : T.card ≤ 2*k := by
    calc
      _ ≤ ∑ e ∈ F, e.toFinset.card := card_biUnion_le
      _ ≤ ∑ _e ∈ F, (2:ℕ) := by
        refine sum_le_sum fun e _ ↦ ?_
        rw [Sym2.card_toFinset]
        split <;> decide
      _ = _ := by rw [sum_const,smul_eq_mul,hk',mul_comm]
  have ha : T ⊆ A := by
    intro x hx
    obtain ⟨e,he,hx'⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hF he)).2 hx'
  obtain ⟨S,hS,hA,hsize⟩ := exists_subsuperset_card_eq ha ht hn
  refine ⟨S,hA,hsize,?_⟩
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G),← hk']
  refine card_le_card fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp (hF he)).1,?_⟩
  exact fun v hv ↦ hS (mem_biUnion.mpr ⟨e,he,hv⟩)

/-- Select all endpoints in the good set, and pad only with good
vertices, so the common-neighbor tests can include every diagonal. -/
theorem endpoint_selection_in (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hk : k ≤ (G.induce (↑A : Set V)).edgeFinset.card) (hn : 2*k ≤ A.card) :
    ∃ e : Fin (Fintype.card V-2*k) ⊕ Fin (2*k) ≃ V,
      (∀ u, returned e u ∈ A) ∧ k ≤ (G.comap (returned e)).edgeFinset.card := by
  obtain ⟨S,hS,hs,hk'⟩ := endpoint_set_in G A hk hn
  obtain ⟨e,he,_,hcard⟩ := split_selection S hs
  exact ⟨e,fun u ↦ hS (he u),hk'.trans_eq (hcard G).symm⟩

theorem endpoint_selection (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : k ≤ G.edgeFinset.card) (hn : 2*k ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V-2*k) ⊕ Fin (2*k) ≃ V,
      k ≤ (G.comap (returned e)).edgeFinset.card := by
  have hh : k ≤ (G.induce (↑(univ : Finset V) : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G),
      filter_true_of_mem (fun _ _ ↦ subset_univ _)]
    exact hk
  obtain ⟨e,_,he⟩ := endpoint_selection_in G univ hh (by rwa [card_univ])
  exact ⟨e,he⟩

#print axioms split_selection
#print axioms bad_selection
#print axioms endpoint_selection_in
#print axioms endpoint_selection
end
end KiwiLean.P6b.Spread
