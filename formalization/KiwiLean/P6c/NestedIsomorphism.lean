import KiwiLean.P6c.DegreeFeasibility
import KiwiLean.P6c.LayerTranspose

/-! A nested family with prescribed center degrees is unique up to relabeling.
Both orientations give actual order isomorphisms, not just equal counts. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B D E : Type}

/-- Isomorphism between the actual orders on the two disjoint unions.
In this convention the domain of the neighborhood map is the upper layer. -/
abbrev LayerIso (N : A → Finset B) (M : D → Finset E) :=
  letI := layerOrder N
  letI := layerOrder M
  (B ⊕ A) ≃o (E ⊕ D)

def layerIsoOfRelabel (N : A → Finset B) (M : D → Finset E)
    (e : A ≃ D) (f : B ≃ E) (h : ∀ a b, b ∈ N a ↔ f b ∈ M (e a)) :
    LayerIso N M := by
  letI := layerOrder N
  letI := layerOrder M
  refine ⟨Equiv.sumCongr f e, ?_⟩
  rintro (a|a) (b|b)
  · exact f.injective.eq_iff
  · exact (h b a).symm
  · exact Iff.rfl
  · exact e.injective.eq_iff

/-- Order leaves by decreasing incidence count. A leaf inside any fixed
neighborhood strictly precedes every leaf outside that neighborhood. -/
theorem nested_leaf_ranks [Fintype A] [Fintype B] [DecidableEq B]
    (N : A → Finset B) (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    {n : ℕ} (hB : Fintype.card B = n) :
    ∃ f : B ≃ Fin n, ∀ a b, b ∈ N a ↔ (f b).val < (N a).card := by
  let incident (b : B) := univ.filter (fun a ↦ b ∈ N a)
  let base : Fin n ≃ B := (Fintype.equivFinOfCardEq hB).symm
  let key : Fin n → ℕᵒᵈ := fun i ↦ OrderDual.toDual (incident (base i)).card
  let g := (Tuple.sort key).trans base
  have mono : Antitone (fun i ↦ (incident (g i)).card) := by
    intro i j hij
    exact Tuple.monotone_sort key hij
  have sep (a : A) (b c : B) (hb : b ∈ N a) (hc : c ∉ N a) : g.symm b < g.symm c := by
    have ss : incident c ⊂ incident b := by
      refine ⟨?_,fun h ↦ hc (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ a,hb⟩))).2⟩
      intro i hi
      have hm := (mem_filter.mp hi).2
      have sub := (hn a i).resolve_right (fun h ↦ hc (h hm))
      exact mem_filter.mpr ⟨mem_univ i,sub hb⟩
    by_contra! h
    exact (not_le_of_gt (card_lt_card ss)) (by simpa using mono h)
  refine ⟨g.symm,?_⟩
  intro a b
  constructor
  · intro hb
    have sub : Iic (g.symm b) ⊆ (N a).map g.symm.toEmbedding := by
      intro i hi
      have hi' : g i ∈ N a := by
        by_contra hn'
        have hh := sep a b (g i) hb hn'
        rw [g.symm_apply_apply] at hh
        exact (not_lt_of_ge (mem_Iic.mp hi)) hh
      exact mem_map.mpr ⟨g i,hi',g.symm_apply_apply i⟩
    have h := card_le_card sub
    rw [card_map,Fin.card_Iic] at h
    exact h
  · intro h
    by_contra hb
    have sub : (N a).map g.symm.toEmbedding ⊆ Iio (g.symm b) := by
      intro i hi
      obtain ⟨c,hc,rfl⟩ := mem_map.mp hi
      exact mem_Iio.mpr (sep a c b hc hb)
    have h' := card_le_card sub
    rw [card_map,Fin.card_Iio] at h'
    exact (not_le_of_gt h) h'

/-- The selected center permutation and the common leaf permutation put
every sorted neighborhood into initial-segment form, including all ties. -/
theorem nested_canonical [Fintype A] [Fintype B] [DecidableEq B]
    (N : A → Finset B) (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    {n r : ℕ} (hB : Fintype.card B = n) (d : Fin r → ℕ)
    (e : Fin r ≃ A) (hd : (fun a ↦ (N a).card) ∘ e = d) :
    ∃ f : B ≃ Fin n, ∀ i b, b ∈ N (e i) ↔ f b ∈ canonicalNeighbors n d i := by
  obtain ⟨f,hf⟩ := nested_leaf_ranks N hn hB
  refine ⟨f,fun i b ↦ ?_⟩
  have he : (N (e i)).card = d i := congrFun hd i
  rw [hf,he]
  simp [canonicalNeighbors]

/-- Matching center degrees alone suffice when the leaf counts agree.
No restriction on zero degrees, full degrees or isolated leaves. -/
theorem nested_isomorphism [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    [DecidableEq B] [DecidableEq E] (N : A → Finset B) (M : D → Finset E)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    (hm : ∀ a b, M a ⊆ M b ∨ M b ⊆ M a)
    (hB : Fintype.card B = Fintype.card E) (e : A ≃ D)
    (hd : ∀ a, (N a).card = (M (e a)).card) :
    ∃ f : B ≃ E, ∀ a b, b ∈ N a ↔ f b ∈ M (e a) := by
  obtain ⟨u,hu⟩ := nested_leaf_ranks N hn hB
  obtain ⟨v,hv⟩ := nested_leaf_ranks M hm rfl
  refine ⟨u.trans v.symm,?_⟩
  intro a b
  rw [hu,hv,hd]
  simp

theorem nested_order_iso [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    [DecidableEq B] [DecidableEq E] (N : A → Finset B) (M : D → Finset E)
    (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    (hm : ∀ a b, M a ⊆ M b ∨ M b ⊆ M a)
    (hB : Fintype.card B = Fintype.card E) (e : A ≃ D)
    (hd : ∀ a, (N a).card = (M (e a)).card) :
    Nonempty (LayerIso N M) ∧ Nonempty (LayerIso (transposeLayer N) (transposeLayer M)) := by
  obtain ⟨f,hf⟩ := nested_isomorphism N M hn hm hB e hd
  refine ⟨⟨layerIsoOfRelabel N M e f hf⟩,⟨layerIsoOfRelabel _ _ f e ?_⟩⟩
  intro b a
  simpa only [mem_transposeLayer] using hf a b

theorem nested_canonical_iso [Fintype A] [Fintype B] [DecidableEq B]
    (N : A → Finset B) (hn : ∀ a b, N a ⊆ N b ∨ N b ⊆ N a)
    {n r : ℕ} (hB : Fintype.card B = n) (d : Fin r → ℕ)
    (e : Fin r ≃ A) (hd : (fun a ↦ (N a).card) ∘ e = d) :
    Nonempty (LayerIso N (canonicalNeighbors n d)) ∧
      Nonempty (LayerIso (transposeLayer N) (transposeLayer (canonicalNeighbors n d))) := by
  obtain ⟨f,hf⟩ := nested_canonical N hn hB d e hd
  have h (a : A) (b : B) : b ∈ N a ↔ f b ∈ canonicalNeighbors n d (e.symm a) := by
    simpa only [e.apply_symm_apply] using hf (e.symm a) b
  refine ⟨⟨layerIsoOfRelabel N _ e.symm f h⟩,⟨layerIsoOfRelabel _ _ f e.symm ?_⟩⟩
  intro b a
  simpa only [mem_transposeLayer] using h a b

#print axioms nested_leaf_ranks
#print axioms nested_canonical
#print axioms nested_order_iso
#print axioms nested_canonical_iso

end
end KiwiLean.P6c
