module

public import KiwiLean.P16a.TerminalPackContract

/-! Disjoint positive-excess objects in a labeled multigraph with
sparse ordinary edges and arbitrarily many loops. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

variable {E V : Type} [DecidableEq E] [DecidableEq V]
namespace TerminalPack

variable {p : E → Finset V} {A B : Finset E}

private lemma remove_small (hB : B ⊆ A) (hn : B.card ≤ 3) (hg : Good p B)
    (ih : Packed p (A \ B)) : Packed p A := by
  obtain ⟨C,hc,hc',hsize⟩ := ih
  have hb : B.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hg.1)
  have hnot : B ∉ C := by
    intro h
    obtain ⟨i,hi⟩ := hb
    exact (mem_sdiff.mp ((hc' B h).1 hi)).2 hi
  refine ⟨insert B C, ?_, ?_, ?_⟩
  · rw [coe_insert]
    exact hc.insert (fun D hd _ => disjoint_left.mpr
      fun _ hi hi' => (mem_sdiff.mp ((hc' D hd).1 hi')).2 hi)
  · intro D hd
    rcases mem_insert.mp hd with rfl|hd
    · exact ⟨hB,hg⟩
    exact ⟨(hc' D hd).1.trans sdiff_subset, (hc' D hd).2⟩
  · rw [card_insert_of_notMem hnot]
    have := card_sdiff_add_card_eq_card hB
    have := card_le_card (biUnion_subset_biUnion_of_subset_left p
      (show A \ B ⊆ A from sdiff_subset))
    omega

private lemma remove_leaf {v : V} {e : E} (he : e ∈ A) (hve : v ∈ p e)
    (hv : ∀ i ∈ A, v ∈ p i → i = e)
    (ih : Packed p (A.erase e)) : Packed p A := by
  obtain ⟨C,hc,hc',hsize⟩ := ih
  refine ⟨C,hc,fun D hd => ⟨(hc' D hd).1.trans (erase_subset _ _), (hc' D hd).2⟩, ?_⟩
  have hsub : (A.erase e).biUnion p ⊂ A.biUnion p := by
    refine (ssubset_iff_of_subset (biUnion_subset_biUnion_of_subset_left p
      (erase_subset e A))).mpr ⟨v,mem_biUnion.mpr ⟨e,he,hve⟩,?_⟩
    intro hh
    obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hh
    exact (mem_erase.mp hi).1 (hv i (mem_erase.mp hi).2 hv')
  rw [card_erase_of_mem he] at hsize
  have := card_lt_card hsub
  omega

lemma pack (hp : Valid p A) (ho : Sparse p A) : Packed p A := by
  induction A using Finset.strongInductionOn generalizing p with
  | _ A ih =>
    have ih' (B : Finset E) (hb : B ⊂ A) : Packed p B :=
      ih B hb (fun e he => hp e (hb.1 he)) (fun O h => ho O (h.trans hb.1))
    rcases A.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,by simp,by simp,by simp⟩
    by_cases hs : ∃ B ⊆ A, B.card ≤ 3 ∧ Good p B
    · obtain ⟨B,hB,hn,hg⟩ := hs
      exact remove_small hB hn hg (ih' _ (sdiff_ssubset hB
        (card_pos.mp (Nat.zero_lt_of_lt hg.1))))
    obtain ⟨v,hv,hd⟩ := low_degree hp ho hne hs
    let T := A.filter fun e => v ∈ p e
    have hT : T.Nonempty := by
      obtain ⟨e,he,he'⟩ := mem_biUnion.mp hv
      exact ⟨e,mem_filter.mpr ⟨he,he'⟩⟩
    change T.card ≤ 2 at hd
    rcases (show T.card = 1 ∨ T.card = 2 from by have := card_pos.mpr hT; omega) with ht|ht
    · obtain ⟨e,h⟩ := card_eq_one.mp ht
      obtain ⟨he,hve⟩ := mem_filter.mp (show e ∈ T by simp [h])
      refine remove_leaf he hve ?_ (ih' _ (erase_ssubset he))
      intro i hi hvi
      have hh : i ∈ T := mem_filter.mpr ⟨hi,hvi⟩
      simpa only [h,mem_singleton] using hh
    obtain ⟨e,f,hne,h⟩ := card_eq_two.mp ht
    obtain ⟨he,hve⟩ := mem_filter.mp (show e ∈ T by simp [h])
    obtain ⟨hf,hvf⟩ := mem_filter.mp (show f ∈ T by simp [h])
    have hv' (i : E) (hi : i ∈ A) (hvi : v ∈ p i) : i = e ∨ i = f := by
      have hh : i ∈ T := mem_filter.mpr ⟨hi,hvi⟩
      simpa only [h,mem_insert,mem_singleton] using hh
    rcases hp e he with he₁|he₂
    · rcases hp f hf with hf₁|hf₂
      · have hh : Disjoint (p e) (p f) := terminals_disjoint hs
          (mem_filter.mpr ⟨he,he₁⟩) (mem_filter.mpr ⟨hf,hf₁⟩) hne
        exact (disjoint_left.mp hh hve hvf).elim
      exact contract hp ho hf he hne.symm hvf hve hf₂
        (fun i hi hvi => (hv' i hi hvi).symm) (fun _ => ih _ (erase_ssubset hf))
    exact contract hp ho he hf hne hve hvf he₂ hv' (fun _ => ih _ (erase_ssubset he))

end TerminalPack

/-- If every family of ordinary edges has at least as many incident
vertices as edges, at least one third of the excess can be packed in
edge-disjoint objects, each using at most two loops. -/
theorem terminal_pack (a b : E → V) (A : Finset E)
    (ho : ∀ O ⊆ A, (∀ e ∈ O, a e ≠ b e) → O.card ≤ (vertices a b O).card) :
    ∃ C : Finset (Finset E), (C : Set (Finset E)).PairwiseDisjoint id ∧
      (∀ B ∈ C, B ⊆ A ∧ (vertices a b B).card < B.card ∧
        (B.filter fun e => a e = b e).card ≤ 2) ∧
      A.card ≤ (vertices a b A).card + 3*C.card := by
  let p (i : E) : Finset V := {a i,b i}
  have hv (B : Finset E) : B.biUnion p = vertices a b B := by
    ext x
    simp only [mem_biUnion, mem_vertices, p, mem_insert, mem_singleton, eq_comm (a := x)]
  have hp : TerminalPack.Valid p A := by
    intro e _
    by_cases h : a e = b e
    · left; simp [p,h]
    · exact Or.inr (card_pair h)
  have ho' : TerminalPack.Sparse p A := by
    intro O hO h
    rw [hv]
    exact ho O hO (fun e he hab => h e he (by simp [p,hab]))
  obtain ⟨C,hc,hc',hn⟩ := TerminalPack.pack hp ho'
  rw [hv] at hn
  refine ⟨C,hc,?_,hn⟩
  intro B hb
  obtain ⟨hB,hv',ht⟩ := hc' B hb
  rw [hv] at hv'
  refine ⟨hB,hv',(card_le_card ?_).trans ht⟩
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,by simp [p,h]⟩

end KiwiLean.P16a
