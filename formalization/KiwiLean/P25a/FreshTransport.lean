import KiwiLean.P25a.RowContacts

/-! R407 §§5 and 7. A finite alternative to constructing a hybrid infinite
indiscernible set. Exchange a fresh point with a common point while fixing
many candidates in the second row. The common point now avoids all moved
parameters, and some candidate must do so as well. Swapping the two and
conjugating back connects the fresh points over the original parameters. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A B : Set α} {a b : α} {S D : Finset α}

def Fresh (G : GroupOn α) (A : Set α) (D : Finset α) (a : α) : Prop :=
  a ∈ A ∧ ∀ y ∈ D, y ∉ fibre G A a

theorem Fresh.mono {T : Finset α} (ha : Fresh G A D a) (sub : T ⊆ D) :
    Fresh G A T a := ⟨ha.1,fun y hy => ha.2 y (sub hy)⟩

theorem RowLaws.used (H : RowLaws G) (row : Row G A) (D : Finset α) :
    ∃ U : Finset α, U.card ≤ D.card ∧ ∀ a ∈ A, a ∉ U → Fresh G A D a := by
  classical
  have one (y : D) : ∃ t, ∀ b, y.val ∈ fibre G A b → t = b := by
    by_cases h : SetIndiscernible G A {y.val}
    · exact ⟨y.val,fun _ k => (k.2.1 h).elim⟩
    obtain ⟨t,ht⟩ := H.repair row h
    exact ⟨t,fun _ => H.unique row ht⟩
  choose t e using one
  exact ⟨univ.image t,card_image_le.trans (by simp),fun a ha off =>
    ⟨ha,fun y hy k => off (mem_image.mpr ⟨⟨y,hy⟩,mem_univ _,e _ _ k⟩)⟩⟩

theorem RowLaws.fresh (H : RowLaws G) (row : Row G A) (D : Finset α) :
    {a | Fresh G A D a}.Infinite := by
  obtain ⟨U,_,out⟩ := H.used row D
  exact (row.large.sdiff U.finite_toSet).mono (fun a ha => out a ha.1 ha.2)

theorem RowLaws.bridge (H : RowLaws G) (left : Row G A) (right : Row G B)
    (card : S.card = 4) (sub : (↑S : Set α) ⊆ A ∩ B) (D : Finset α) :
    ∃ a, Fresh G A D a ∧ ∃ g : G, Fixes G D g ∧ g.val a ∈ B := by
  classical
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < S.card by omega)
  have ac := (sub hc).1
  have bc := (sub hc).2
  have common := H.four left right S card sub (sub hc)
  have room : (B \ fibre G A c).Infinite := by
    rw [common]
    exact (right.large.sdiff (Set.finite_singleton c)).mono
      (fun _ ht => ⟨ht.1,H.internal right ht.1 ht.2⟩)
  obtain ⟨a,fresh,large⟩ := H.spare left (H.fresh left (D ∪ S)).nontrivial room
  have fa : Fresh G A (D ∪ S) a := fresh
  obtain ⟨U,inU,size⟩ := large.exists_subset_card_eq (D.card+1)
  have avoid : ∀ t ∈ S.erase c ∪ U, t ∉ fibre G A a ∧ t ∉ fibre G A c := by
    intro t ht
    rcases mem_union.mp ht with s | u
    · obtain ⟨ne,hs⟩ := mem_erase.mp s
      exact ⟨fa.2 t (mem_union_right _ hs),H.internal left (sub hs).1 ne⟩
    exact ⟨(inU u).2,(inU u).1.2⟩
  obtain ⟨g,fg,ga,gc⟩ := H.free left fa.1 ac _ avoid
  have inside (t : α) (ht : t ∈ S) : g.val t ∈ A := by
    by_cases e : t = c
    · rw [e,gc]
      exact fa.1
    rw [fg t (mem_union_left _ (mem_erase.mpr ⟨e,ht⟩))]
    exact (sub ht).1
  let T := D.map g.val.toEmbedding
  have moved : ∀ z ∈ T, z ∉ fibre G B c := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    rw [← common,← ga]
    exact fun k => fa.2 y (mem_union_left _ hy)
      ((H.transfer left left S card (fun _ ht => (sub ht).1) fa.1 g inside (ga.symm ▸ ac) y).mp k)
  obtain ⟨R,le,e⟩ := H.used right T
  have small : R.card < U.card := by
    rw [size]
    exact Nat.lt_succ_of_le (le.trans (card_map _).le)
  obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card small
  have bb := (inU hb).1.1
  have fb := e b bb out
  obtain ⟨h,fh,hc',_⟩ := H.free right bc bb T (fun y hy => ⟨moved y hy,fb.2 y hy⟩)
  refine ⟨a,fa.mono subset_union_left,g⁻¹*h*g,?_,?_⟩
  · intro y hy
    change g.val.symm (h.val (g.val y)) = y
    rw [fh (g.val y) (mem_map_of_mem g.val.toEmbedding hy),g.val.symm_apply_apply]
  · change g.val.symm (h.val (g.val a)) ∈ B
    rw [ga,hc']
    have eq : g.val.symm b = b := g.val.symm_apply_eq.mpr (fg b (mem_union_right _ hb)).symm
    rwa [eq]

#print axioms RowLaws.bridge
end KiwiLean.P25a
