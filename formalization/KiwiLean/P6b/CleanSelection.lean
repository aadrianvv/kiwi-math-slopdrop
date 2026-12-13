import KiwiLean.P6b.ProfileInside
import KiwiLean.P6b.EndpointSelection

/-! A bounded bad set and boundedly many internal good edges admit
a single fixed-size exceptional set. Padding is harmless here. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6b.TwoPart Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] {L : ℕ}

theorem clean_selection (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hL : (Aᶜ).card+2*(G.induce (↑A : Set V)).edgeFinset.card ≤ L)
    (hn : L ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V-L) ⊕ Fin L ≃ V, (∀ w, baseMap e w ∈ A) ∧
      ∀ x y, ¬ G.Adj (baseMap e x) (baseMap e y) := by
  let F := G.edgeFinset.filter (fun f ↦ f.toFinset ⊆ A)
  let T := F.biUnion Sym2.toFinset
  have ht : T.card ≤ 2*(G.induce (↑A : Set V)).edgeFinset.card := by
    calc
      _ ≤ ∑ e ∈ F, e.toFinset.card := card_biUnion_le
      _ ≤ ∑ _e ∈ F, (2:ℕ) := by
        refine sum_le_sum fun e _ ↦ ?_
        rw [Sym2.card_toFinset]
        split <;> decide
      _ = _ := by
        unfold F
        rw [sum_const,smul_eq_mul,mul_comm,SimpleGraph.card_filter_edgeFinset_toFinset_subset
          (G := G)]
  have hs : (Aᶜ ∪ T).card ≤ L :=
    (card_union_le _ _).trans ((Nat.add_le_add_left ht _).trans hL)
  obtain ⟨S,hS,_,hk⟩ := exists_subsuperset_card_eq (subset_univ (Aᶜ ∪ T)) hs (by rwa [card_univ])
  obtain ⟨e,_,he,_⟩ := split_selection S hk
  have ha (w) : baseMap e w ∈ A := by
    by_contra hb
    exact he w (hS (mem_union_left _ (mem_compl.mpr hb)))
  refine ⟨e,ha,?_⟩
  intro x y hxy
  let f := Sym2.mk (baseMap e x) (baseMap e y)
  have hf : f ∈ F := by
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy,?_⟩
    rw [show f.toFinset = {baseMap e x,baseMap e y} from Sym2.toFinset_mk_eq]
    exact insert_subset_iff.mpr ⟨ha x,singleton_subset_iff.mpr (ha y)⟩
  have hx : baseMap e x ∈ f.toFinset := by simp [f]
  exact he x (hS (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,hx⟩)))

theorem independent_selection (G : SimpleGraph V) (c : V → I) (A : Finset V)
    (hL : (Aᶜ).card+2*((insideGraph G c).induce (↑A : Set V)).edgeFinset.card ≤ L)
    (hn : L ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V-L) ⊕ Fin L ≃ V, (∀ w, baseMap e w ∈ A) ∧
      ∀ x y, (G.comap (baseMap e)).Adj x y → c (baseMap e x) ≠ c (baseMap e y) := by
  obtain ⟨e,ha,he⟩ := clean_selection (insideGraph G c) A hL hn
  exact ⟨e,ha,fun x y h heq ↦ he x y ⟨h,heq⟩⟩

#print axioms clean_selection
#print axioms independent_selection
end
end KiwiLean.P6b.Spread
