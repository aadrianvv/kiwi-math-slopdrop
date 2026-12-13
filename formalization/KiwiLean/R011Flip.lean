import KiwiLean.R011Twin
import KiwiLean.R011Forms
import KiwiLean.R011Peak

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I K : Finset α} {A B : Finset (Finset α)}
    {P N : α → Finset α} {t : ℕ}

private theorem Box.flip (box : Box s A I K P N) {i : α} (hi : i ∈ I) :
    ∃ C : Finset (Finset α),
      (∀ a ∈ C, Disjoint a (P i ∪ N i)) ∧
      A = C.image (fun a => a ∪ P i) ∪ C.image (fun a => a ∪ N i) := by
  let R (U : Finset α) := K ∪ (U.erase i).biUnion P ∪ ((I \ U).erase i).biUnion N
  refine ⟨I.powerset.image R,?_,?_⟩
  · intro a ha
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    have ui := mem_powerset.mp hu
    refine disjoint_left.mpr ?_
    intro x hx xd
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with k|p
      · exact disjoint_left.mp box.fixed k (mem_biUnion.mpr ⟨i,hi,xd⟩)
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp p
      obtain ⟨ne,ju⟩ := mem_erase.mp hj
      exact disjoint_left.mp (box.dis j (ui ju) i hi ne) (mem_union_left _ hx) xd
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
    obtain ⟨ne,ju⟩ := mem_erase.mp hj
    exact disjoint_left.mp (box.dis j (mem_sdiff.mp ju).1 i hi ne) (mem_union_right _ hx) xd
  have pos (U : Finset α) : R U ∪ P i = K ∪ (insert i U).biUnion P ∪ (I \ insert i U).biUnion N := by
    ext x
    simp only [R,mem_union,mem_biUnion,mem_insert,mem_sdiff,mem_erase]
    grind
  have neg (U : Finset α) : R U ∪ N i = K ∪ (U.erase i).biUnion P ∪ (I \ U.erase i).biUnion N := by
    ext x
    simp only [R,mem_union,mem_biUnion,mem_sdiff,mem_erase]
    grind
  ext a
  rw [box.members]
  constructor
  · rintro ⟨U,hu,rfl⟩
    have mem := mem_image_of_mem R (mem_powerset.mpr hu)
    by_cases h : i ∈ U
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem,by rw [pos,insert_eq_of_mem h]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem,by rw [neg,erase_eq_of_notMem h]⟩)
  · intro ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨a,hax,rfl⟩ := mem_image.mp h
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hax
      exact ⟨insert i U,insert_subset hi (mem_powerset.mp hu),pos U⟩
    obtain ⟨a,hax,rfl⟩ := mem_image.mp h
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hax
    exact ⟨U.erase i,(erase_subset ..).trans (mem_powerset.mp hu),neg U⟩

theorem Box.balance (box : Box s A I K P N) (h : Cross A B t) :
    ∀ i ∈ I, ∀ b ∈ B, (b ∩ P i).card = (b ∩ N i).card := by
  intro i hi b hb
  obtain ⟨C,dis,e⟩ := box.flip hi
  have ne : A.Nonempty := ⟨_,(box.members _).mpr ⟨∅,empty_subset _,rfl⟩⟩
  have nc : C.Nonempty := by
    by_contra hn
    simp [e,not_nonempty_iff_eq_empty.mp hn] at ne
  obtain ⟨a,ha⟩ := nc
  have hp := h _ (e.symm ▸ mem_union_left _ (mem_image_of_mem (fun d => d ∪ P i) ha)
    : a ∪ P i ∈ A) b hb
  have hn := h _ (e.symm ▸ mem_union_right _ (mem_image_of_mem (fun d => d ∪ N i) ha)
    : a ∪ N i ∈ A) b hb
  rw [inter_comm,inter_union_distrib_left,card_union_of_disjoint
    ((dis a ha).mono inter_subset_right (inter_subset_right.trans subset_union_left))] at hp
  rw [inter_comm,inter_union_distrib_left,card_union_of_disjoint
    ((dis a ha).mono inter_subset_right (inter_subset_right.trans subset_union_right))] at hn
  omega


private theorem half_avoid {C : Finset (Finset α)} {X Y : Finset α}
    (dis : ∀ a ∈ C, Disjoint a (X ∪ Y)) (xy : Disjoint X Y)
    (e : A = C.image (fun a => a ∪ X) ∪ C.image (fun a => a ∪ Y)) :
    ∃ G ⊆ A, A.card ≤ 2*G.card ∧ ∀ a ∈ G, Disjoint a X := by
  have inj : Set.InjOn (fun a => a ∪ Y) (↑C : Set (Finset α)) := by
    intro a ha b hb eq
    change a ∪ Y = b ∪ Y at eq
    have da := disjoint_left.mp (dis a ha)
    have db := disjoint_left.mp (dis b hb)
    ext x
    have h : x ∈ a ∪ Y ↔ x ∈ b ∪ Y := by rw [eq]
    simp only [mem_union] at h
    exact ⟨fun k => (h.mp (.inl k)).resolve_right (fun y => da k (mem_union_right _ y)),
      fun k => (h.mpr (.inl k)).resolve_right (fun y => db k (mem_union_right _ y))⟩
  refine ⟨_,show C.image (fun a => a ∪ Y) ⊆ A by rw [e]; exact subset_union_right,?_,?_⟩
  · rw [e,card_image_of_injOn inj,two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  intro a ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  exact disjoint_union_left.mpr ⟨(dis d hd).mono_right subset_union_left,xy.symm⟩

/-- A repeated coordinate on either side of one binary choice forces
the opposite family to take exactly one point on each side. -/
theorem Box.wide_one (box : Box s A I K P N) (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (hn : 2*t ≤ s.card+1) (eq : (A.card : ℚ)*B.card = opt s.card t)
    (upper : ∀ {u : Finset α} {C D : Finset (Finset α)} {r : ℕ},
      OnGround u C → OnGround u D → Cross C D r → (C.card : ℚ)*D.card ≤ opt u.card r)
    {i : α} (hi : i ∈ I) (wide : 2 ≤ (P i).card ∨ 2 ≤ (N i).card) :
    ∀ b ∈ B, (b ∩ P i).card = 1 ∧ (b ∩ N i).card = 1 := by
  obtain ⟨C,dis,e⟩ := box.flip hi
  have ne : A.Nonempty := ⟨_,(box.members _).mpr ⟨∅,empty_subset _,rfl⟩⟩
  have nc : C.Nonempty := by
    by_contra hn
    simp [e,not_nonempty_iff_eq_empty.mp hn] at ne
  obtain ⟨a,ha'⟩ := nc
  have pos : a ∪ P i ∈ A := e.symm ▸ mem_union_left _ (mem_image_of_mem (fun d => d ∪ P i) ha')
  have neg : a ∪ N i ∈ A := e.symm ▸ mem_union_right _ (mem_image_of_mem (fun d => d ∪ N i) ha')
  have pn := (box.sides i hi).2.2
  intro b bb
  have bal := box.balance h i hi b bb
  rcases wide with wide|wide
  · have one := twin ha hb h hn eq upper (subset_union_right.trans (ha _ pos))
      wide ⟨_,pos,subset_union_right⟩ (half_avoid dis pn e) b bb
    exact ⟨one,bal.symm.trans one⟩
  · have one := twin ha hb h hn eq upper (subset_union_right.trans (ha _ neg))
      wide ⟨_,neg,subset_union_right⟩ (half_avoid (fun d hd => by rw [union_comm]; exact dis d hd)
        pn.symm (e.trans (union_comm ..))) b bb
    exact ⟨bal.trans one,one⟩

end KiwiLean.R011
