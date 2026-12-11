import KiwiLean.Wave5_7.Treewidth

namespace KiwiLean.Wave5_7
open SimpleGraph Relation

def parentTree {T : Type*} (root : T) (par : T → T) (rank : T → ℕ)
    (hRank : ∀ t, t ≠ root → rank (par t) < rank t) : SimpleGraph T where
  Adj a b := (a ≠ root ∧ par a = b) ∨ (b ≠ root ∧ par b = a)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun t => by
    rintro (⟨hn,h⟩ | ⟨hn,h⟩) <;> simpa [h] using hRank t hn⟩

theorem parentTree_reach {T : Type*} (root : T) (par : T → T) (rank : T → ℕ)
    (hRank : ∀ t, t ≠ root → rank (par t) < rank t) (t : T) :
    (parentTree root par rank hRank).Reachable t root := by
  by_cases h : t = root
  · subst t; rfl
  · exact (Adj.reachable (G:=parentTree root par rank hRank) (Or.inl ⟨h,rfl⟩)).trans
      (parentTree_reach root par rank hRank (par t))
termination_by rank t
decreasing_by exact hRank t h

theorem parentTree_isTree {T : Type*} [Fintype T] (root : T) (par : T → T) (rank : T → ℕ)
    (hRank : ∀ t, t ≠ root → rank (par t) < rank t) :
    (parentTree root par rank hRank).IsTree := by
  classical
  let G := parentTree root par rank hRank
  refine isTree_iff_connected_and_card.mpr ⟨?_,?_⟩
  · let : Nonempty T := ⟨root⟩
    exact ⟨fun a b => (parentTree_reach root par rank hRank a).trans
      (parentTree_reach root par rank hRank b).symm⟩
  · let f : {t : T // t ≠ root} → G.edgeSet := fun t =>
      ⟨s(t.val,par t.val), (mem_edgeSet _).mpr (Or.inl ⟨t.property,rfl⟩)⟩
    have hi : Function.Injective f := by
      intro a b h
      have hh := congrArg Subtype.val h
      change s(a.val,par a.val) = s(b.val,par b.val) at hh
      obtain ⟨h,_⟩ | ⟨h,k⟩ := Sym2.eq_iff.mp hh
      · exact Subtype.ext h
      · have ha := hRank a.val a.property
        have hb := hRank b.val b.property
        rw [k] at ha
        rw [← h] at hb
        omega
    have hs : Function.Surjective f := by
      rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨hn,hh⟩ | ⟨hn,hh⟩ := show G.Adj a b from (mem_edgeSet _).mp he
        · exact ⟨⟨a,hn⟩,Subtype.ext (by change s(a,par a) = s(a,b); rw [hh])⟩
        · exact ⟨⟨b,hn⟩,Subtype.ext (by change s(b,par b) = s(a,b); rw [hh,Sym2.eq_swap])⟩
    have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
    have hT : Nat.card {t : T // t ≠ root} + 1 = Nat.card T := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have h := Fintype.card_pos (α:=T) (h:=⟨root⟩)
      omega
    change Nat.card G.edgeSet + 1 = Nat.card T
    rw [← hcard]
    exact hT

theorem parentTree_induce_connected {T : Type*} (root : T) (par : T → T) (rank : T → ℕ)
    (hRank : ∀ t, t ≠ root → rank (par t) < rank t)
    (s : Set T) (a : T) (ha : a ∈ s)
    (hPar : ∀ t ∈ s, t ≠ a → t ≠ root ∧ par t ∈ s) :
    ((parentTree root par rank hRank).induce s).Preconnected := by
  let G := parentTree root par rank hRank
  have reached (t : s) : (G.induce s).Reachable t ⟨a,ha⟩ := by
    induction hn : rank t.val using Nat.strong_induction_on generalizing t with
    | h n ih =>
      by_cases h : t.val = a
      · exact (show t = ⟨a,ha⟩ from Subtype.ext h) ▸ Reachable.rfl
      · obtain ⟨ht,hp⟩ := hPar t.val t.property h
        let p : s := ⟨par t.val,hp⟩
        have hed : (G.induce s).Adj t p := Or.inl ⟨ht,rfl⟩
        exact hed.reachable.trans (ih (rank p.val) (hn ▸ hRank t.val ht) p rfl)
  exact fun u v => (reached u).trans (reached v).symm

end KiwiLean.Wave5_7
