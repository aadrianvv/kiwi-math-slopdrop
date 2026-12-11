import KiwiLean.PavingExtremal.Wave49_1Large

namespace KiwiLean.Wave49_1
open scoped BigOperators
variable {E : Type*} [DecidableEq E] [Fintype E]

noncomputable def lineOf (P : Hyperplanes E 3) (U : Finset E) : Finset E :=
  if h : U.card=2 then Classical.choose (P.cover_small U h) else ∅

theorem lineOf_data (P : Hyperplanes E 3) {U : Finset E} (hU : U.card=2) :
    lineOf P U∈P.blocks ∧ U⊆lineOf P U := by
  rw [lineOf,dite_eq_left hU]
  exact Classical.choose_spec (P.cover_small U hU)

def singleBasisFamily (H : Finset E) : Finset (Finset E) :=
  ((outside H) ×ˢ H.powersetCard 2).image fun p => insert p.1 p.2

noncomputable def doubleBasisFamily (P : Hyperplanes E 3) (H : Finset E) : Finset (Finset E) :=
  ((outside H).powersetCard 2).biUnion fun U => (H \ lineOf P U).image fun x => insert x U

omit [Fintype E] in
theorem insert_card_inter (H U : Finset E) {x : E} (hx : x∉H) (hU : U⊆H) :
    insert x U ∩ H=U := by
  ext y
  simp only [Finset.mem_inter,Finset.mem_insert]
  constructor
  · rintro ⟨rfl|h,h'⟩
    · exact (hx h').elim
    · exact h
  · exact fun h => ⟨Or.inr h,hU h⟩

theorem singleFamily_shape (H S : Finset E) (hS : S∈singleBasisFamily H) :
    (S∩H).card=2 := by
  obtain ⟨⟨x,U⟩,hp,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hx,hu⟩ := Finset.mem_product.mp hp
  obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp hu
  rw [insert_card_inter H U (Finset.mem_sdiff.mp hx).2 hU,hc]

theorem singleFamily_sub (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks) :
    singleBasisFamily H ⊆ bases P := by
  intro S hS
  obtain ⟨⟨x,U⟩,hp,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hx,hu⟩ := Finset.mem_product.mp hp
  obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp hu
  have hxH := (Finset.mem_sdiff.mp hx).2
  refine (mem_bases P _).mpr ⟨?_,?_⟩
  · change (insert x U).card=3
    rw [Finset.card_insert_of_notMem (fun h => hxH (hU h)),hc]
  · intro G hG hUG
    have eq := small_unique P (by decide) U (le_of_eq hc.symm) H G hH hG hU
      (fun _ h => hUG (Finset.mem_insert_of_mem h))
    exact hxH (eq ▸ hUG (Finset.mem_insert_self _ _))

theorem card_singleFamily (H : Finset E) :
    (singleBasisFamily H).card=(outside H).card*H.card.choose 2 := by
  unfold singleBasisFamily
  rw [Finset.card_image_of_injOn,Finset.card_product,Finset.card_powersetCard]
  intro a ha b hb he
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
  have hsa := (Finset.mem_powersetCard.mp ha₂).1
  have hsb := (Finset.mem_powersetCard.mp hb₂).1
  have hxa := (Finset.mem_sdiff.mp ha₁).2
  have hxb := (Finset.mem_sdiff.mp hb₁).2
  have hs := congrArg (· ∩ H) he
  rw [insert_card_inter H _ hxa hsa,insert_card_inter H _ hxb hsb] at hs
  change insert a.1 a.2=insert b.1 b.2 at he
  have hv : a.1∈insert b.1 b.2 := he ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hv with hh|hh
  · exact Prod.ext hh hs
  · exact (hxa (hsb hh)).elim

theorem double_data (P : Hyperplanes E 3) (H : Finset E) {U : Finset E}
    (hU : U∈(outside H).powersetCard 2) {x : E} (hx : x∈H \ lineOf P U) :
    (insert x U)∈bases P ∧ (insert x U)∩H={x} ∧
      (insert x U)∩outside H=U := by
  obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp hU
  obtain ⟨hx,hxL⟩ := Finset.mem_sdiff.mp hx
  have hxO : x∉outside H := fun hh => (Finset.mem_sdiff.mp hh).2 hx
  have hd := lineOf_data P hc
  refine ⟨(mem_bases P _).mpr ⟨?_,?_⟩,?_,insert_card_inter _ _ hxO hU⟩
  · rw [Finset.card_insert_of_notMem (fun h => hxO (hU h)),hc]
  · intro G hG hsub
    have he := small_unique P (by decide) U (le_of_eq hc.symm) (lineOf P U) G hd.1 hG hd.2
      (fun _ h => hsub (Finset.mem_insert_of_mem h))
    exact hxL (he ▸ hsub (Finset.mem_insert_self _ _))
  · ext e
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|hu,hh⟩
      · rfl
      · exact ((Finset.mem_sdiff.mp (hU hu)).2 hh).elim
    · rintro rfl
      exact ⟨Or.inl rfl,hx⟩

theorem doubleFamily_sub (P : Hyperplanes E 3) (H : Finset E) : doubleBasisFamily P H ⊆ bases P := by
  intro S hS
  obtain ⟨U,hU,h⟩ := Finset.mem_biUnion.mp hS
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  exact (double_data P H hU hx).1

theorem doubleFamily_shape (P : Hyperplanes E 3) (H S : Finset E) (hS : S∈doubleBasisFamily P H) :
    (S∩H).card=1 := by
  obtain ⟨U,hU,h⟩ := Finset.mem_biUnion.mp hS
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  rw [(double_data P H hU hx).2.1,Finset.card_singleton]

theorem card_doubleFamily (P : Hyperplanes E 3) (H : Finset E) :
    (doubleBasisFamily P H).card =
      ∑ U∈(outside H).powersetCard 2,(H \ lineOf P U).card := by
  have inj (U : Finset E) (hU : U∈(outside H).powersetCard 2) :
      Set.InjOn (fun x => insert x U) (↑(H \ lineOf P U) : Set E) := by
    intro a ha b hb he
    have he' := congrArg (· ∩ H) he
    rw [(double_data P H hU ha).2.1,(double_data P H hU hb).2.1] at he'
    exact Finset.singleton_injective he'
  have pair : ∀ U∈(outside H).powersetCard 2, ∀ V∈(outside H).powersetCard 2, U≠V →
      Disjoint ((H \ lineOf P U).image fun x => insert x U)
               ((H \ lineOf P V).image fun x => insert x V) := by
    intro U hU V hV hn
    apply Finset.disjoint_left.mpr
    intro S hu hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hv
    have eq := congrArg (· ∩ outside H) he
    rw [(double_data P H hV hy).2.2,(double_data P H hU hx).2.2] at eq
    exact hn eq.symm
  rw [doubleBasisFamily,Finset.card_biUnion pair]
  apply Finset.sum_congr rfl
  exact fun U hU => Finset.card_image_of_injOn (inj U hU)

theorem double_lower (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks) :
    (outside H).card.choose 2*(H.card-1)≤(doubleBasisFamily P H).card := by
  rw [card_doubleFamily]
  have e : (outside H).card.choose 2*(H.card-1) =
      ∑ U∈(outside H).powersetCard 2,(H.card-1) := by simp
  rw [e]
  apply Finset.sum_le_sum
  intro U hU
  have hU' := Finset.mem_powersetCard.mp hU
  have l := lineOf_data P hU'.2
  have hn : H≠lineOf P U := by
    intro eq
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<U.card)
    exact (Finset.mem_sdiff.mp (hU'.1 hx)).2 (eq ▸ l.2 hx)
  have hb := P.pair_inter H hH (lineOf P U) l.1 hn
  have he : H \ lineOf P U = H \ (H∩lineOf P U) := by ext x; simp
  rw [he,Finset.card_sdiff_of_subset Finset.inter_subset_left]
  omega

theorem fixed_line_lower (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks) :
    (outside H).card*H.card.choose 2+(outside H).card.choose 2*(H.card-1)≤(bases P).card := by
  have hd : Disjoint (singleBasisFamily H) (doubleBasisFamily P H) := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have e := singleFamily_shape H S hs
    have f := doubleFamily_shape P H S ht
    omega
  have hu := Finset.card_le_card (Finset.union_subset (singleFamily_sub P H hH) (doubleFamily_sub P H))
  rw [Finset.card_union_of_disjoint hd,card_singleFamily] at hu
  exact (Nat.add_le_add_left (double_lower P H hH) _).trans hu

#print axioms fixed_line_lower
end KiwiLean.Wave49_1
