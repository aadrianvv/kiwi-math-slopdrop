import KiwiLean.P25a.FreshMarker

/-! Sufficient local conditions for the two cuts used in R407 §8.
For an unordered row six selected points suffice, independently of the
other cut's frame size. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] [Countable α] {G : GroupOn α} {A X : Set α}
    {W S : Finset α} {m : ℕ}

omit [Countable α] in
theorem enlarged_stable (s : Stable (guard G S) X) (T : Finset α) :
    Stable (guard G (T ∪ S)) X := s.sub
  (fun _ hg => ⟨hg.1,fun t ht => hg.2 t (mem_union_right _ ht)⟩)

theorem balanced_cut (cl : Closed G) (o : Oligo G Set.univ)
    (s : Stable (guard G S) X) (fin : ExteriorFinite G X) (small : S.card ≤ m)
    (l : m < (side W X).card) (r : m < (side W Xᶜ).card) : CanCut G m W := by
  have b := fin.supported cl s
  have d := b.compl cl o s
  have dis : Disjoint (side W X) (side W Xᶜ) :=
    disjoint_left.mpr (fun _ h k => (mem_side.mp k).2 (mem_side.mp h).2)
  have size := congrArg Finset.card (side_union W X)
  rw [card_union_of_disjoint dis] at size
  refine ⟨X,S,S,s,small,small,card_pos.mp (by omega),card_pos.mp (by omega),?_,?_,?_⟩
  · exact lt_of_le_of_lt (card_union_le ..) (by omega)
  · exact lt_of_le_of_lt (card_union_le ..) (by omega)
  intro F
  exact And.intro (b.independent cl (enlarged_stable s _)
    (fun _ ht hx => mem_union_left _ (mem_side.mpr ⟨ht,hx⟩)))
    (d.independent cl (enlarged_stable s.compl _)
      (fun _ ht hx => mem_union_left _ (mem_side.mpr ⟨ht,hx⟩)))

omit [Countable α] in
theorem RowLaws.named (H : RowLaws G) (row : Row G A) {a : α} (ha : a ∈ A)
    (size : S.card = 4) (sub : (↑S : Set α) ⊆ A) :
    Stable (guard G (insert a S)) (fibre G A a) := by
  intro g hg x hx
  let f : G := ⟨g,hg.1⟩
  have e : f.val a = a := hg.2 a (mem_insert_self ..)
  have fix : Fixes G S f := fun t ht => hg.2 t (mem_insert_of_mem ht)
  simpa only [e] using (H.move row S size sub ha f fix (e.symm ▸ ha) x).mpr hx

theorem row_cut (H : RowLaws G) (cl : Closed G) (o : Oligo G Set.univ)
    (row : Row G A) (fin : ∀ a ∈ A, ExteriorFinite G (fibre G A a))
    (hm : 5 ≤ m) (large : 6 ≤ (side W A).card) : CanCut G m W := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (side W A).card by omega)
  obtain ⟨aw,aa⟩ := mem_side.mp ha
  have five : 5 ≤ ((side W A).erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 4 ≤ ((side W A).erase a).card by omega)
  obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < ((side W A).erase a).card by omega)
  obtain ⟨ba,bh⟩ := mem_erase.mp hb
  obtain ⟨bw,ab⟩ := mem_side.mp bh
  let X := fibre G A a
  have ax : a ∈ X := row.self aa
  have bx : b ∉ X := H.internal row ab ba
  have inside (t : α) (ht : t ∈ S) : t ∈ W ∧ t ∈ A ∧ t ∉ X := by
    obtain ⟨ne,k⟩ := mem_erase.mp (sub ht)
    obtain ⟨tw,ta⟩ := mem_side.mp k
    exact ⟨tw,ta,H.internal row ta ne⟩
  have sa : (↑S : Set α) ⊆ A := fun _ h => (inside _ h).2.1
  have named := H.named row aa size sa
  have supp := (fin a aa).supported cl named
  have ext := supp.compl cl o named
  have ub : (insert a S).card ≤ m := (card_insert_le ..).trans (by omega)
  refine ⟨X,insert a S,S,named,ub,by omega,⟨a,mem_side.mpr ⟨aw,ax⟩⟩,
    ⟨b,mem_side.mpr ⟨bw,bx⟩⟩,?_,?_,?_⟩
  · apply card_lt_card
    have le : side W X ∪ insert a S ⊆ W := by
      intro t ht
      rcases mem_union.mp ht with h|h
      · exact (mem_side.mp h).1
      rcases mem_insert.mp h with rfl|hs
      · exact aw
      exact (inside _ hs).1
    exact ⟨le,fun h => by simpa [ba,out,bx] using h bw⟩
  · apply card_lt_card
    have le : side W Xᶜ ∪ S ⊆ W :=
      fun _ h => (mem_union.mp h).elim (fun k => (mem_side.mp k).1) (fun k => (inside _ k).1)
    exact ⟨le,fun h => by simpa [ax,show a ∉ S from fun k => (inside _ k).2.2 ax] using h aw⟩
  intro F
  let E := side F Xᶜ ∪ S
  let p : Frame G A E := ⟨H,row,cl,S,size,sa,subset_union_right⟩
  have fresh : Fresh G A E a := ⟨aa,fun _ h => (mem_union.mp h).elim
    (fun k => (mem_side.mp k).2) (fun k => (inside _ k).2.2)⟩
  change Independent G F (side F (fibre G A a) ∪ insert a S) (fibre G A a) ∧
    Independent G F E (fibre G A a)ᶜ
  exact And.intro (supp.independent cl (enlarged_stable named _)
    (fun _ ht hx => mem_union_left _ (mem_side.mpr ⟨ht,hx⟩)))
    (p.independent fresh ext (fun _ ht hx => mem_union_left _ (mem_side.mpr ⟨ht,hx⟩)))

#print axioms balanced_cut
#print axioms row_cut
end KiwiLean.P25a
