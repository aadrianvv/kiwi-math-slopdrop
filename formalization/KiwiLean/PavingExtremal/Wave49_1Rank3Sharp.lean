import KiwiLean.PavingExtremal.Wave49_1Rank3

namespace KiwiLean.Wave49_1
open scoped BigOperators
variable {E : Type*} [DecidableEq E] [Fintype E]

def lineBound (H : Finset E) : ℕ :=
  (outside H).card*H.card.choose 2+(outside H).card.choose 2*(H.card-1)

theorem outside_plus_inside (H : Finset E) :
    (outside H).card+H.card=Fintype.card E := by
  simpa [outside] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)

theorem pairLine_inter_le (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks)
    (U : Finset E) (hU : U∈(outside H).powersetCard 2) :
    (H∩lineOf P U).card≤1 := by
  have q := Finset.mem_powersetCard.mp hU
  have l := lineOf_data P q.2
  have hn : H≠lineOf P U := by
    intro e
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<U.card)
    exact (Finset.mem_sdiff.mp (q.1 hx)).2 (e ▸ l.2 hx)
  exact P.pair_inter _ hH _ l.1 hn

theorem union_families_of_equality (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks)
    (he : (bases P).card=lineBound H) :
    singleBasisFamily H ∪ doubleBasisFamily P H = bases P ∧
      (doubleBasisFamily P H).card=(outside H).card.choose 2*(H.card-1) := by
  have hd : Disjoint (singleBasisFamily H) (doubleBasisFamily P H) := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have e := singleFamily_shape H S hs
    have f := doubleFamily_shape P H S ht
    omega
  have hsub := Finset.union_subset (singleFamily_sub P H hH) (doubleFamily_sub P H)
  have hu := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,card_singleFamily] at hu
  have db := double_lower P H hH
  unfold lineBound at he
  have hc : (doubleBasisFamily P H).card=(outside H).card.choose 2*(H.card-1) := by omega
  refine ⟨Finset.eq_of_subset_of_card_le hsub ?_,hc⟩
  rw [Finset.card_union_of_disjoint hd,card_singleFamily,hc,he]

theorem equality_off_triple (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks)
    (he : (bases P).card=lineBound H) {S : Finset E} (hs : S⊆outside H) :
    S∉bases P := by
  intro hB
  have hin := (union_families_of_equality P H hH he).1.symm ▸ hB
  have hzero : S∩H=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp (hs a)).2 b
  rcases Finset.mem_union.mp hin with h|h
  · have j := singleFamily_shape H S h; simp [hzero] at j
  · have j := doubleFamily_shape P H S h; simp [hzero] at j

theorem equality_pair_inter (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks)
    (he : (bases P).card=lineBound H) {U : Finset E}
    (hU : U∈(outside H).powersetCard 2) :
    (H∩lineOf P U).card=1 := by
  have hadd := (union_families_of_equality P H hH he).2
  rw [card_doubleFamily] at hadd
  have hconstant : (outside H).card.choose 2*(H.card-1) =
      ∑ V∈(outside H).powersetCard 2,(H.card-1) := by simp
  rw [hconstant] at hadd
  have hJ (V : Finset E) : (H \ lineOf P V).card = H.card-(H∩lineOf P V).card := by
    have hh : H \ lineOf P V=H \ (H∩lineOf P V) := by ext x; simp
    rw [hh,Finset.card_sdiff_of_subset Finset.inter_subset_left]
  have hPt (V : Finset E) (hv : V∈(outside H).powersetCard 2) :
      H.card-1≤(H \ lineOf P V).card := by
    rw [hJ]
    have := pairLine_inter_le P H hH V hv
    omega
  have hc := P.size_low H hH
  have hv := pairLine_inter_le P H hH U hU
  by_contra! hn
  have hstrict : H.card-1<(H \ lineOf P U).card := by rw [hJ]; omega
  have hh := Finset.sum_lt_sum hPt ⟨U,hU,hstrict⟩
  omega

theorem equality_two_lines (P : Hyperplanes E 3) (H : Finset E) (hH : H∈P.blocks)
    (hO : 2≤(outside H).card) (he : (bases P).card=lineBound H) :
    ∃ x∈H, ∃ G∈P.blocks, G=insert x (outside H) ∧
      ∀ J∈P.blocks,J ≠ H → J ≠ G → J.card=2 := by
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq hO
  have hf := Finset.mem_powersetCard.mpr ⟨hU,hUc⟩
  let G := lineOf P U
  have hG : G∈P.blocks ∧ U⊆G := lineOf_data P hUc
  have hi : (H∩G).card=1 := equality_pair_inter P H hH he hf
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hi
  have hxi : x∈H∩G := by rw [hx]; exact Finset.mem_singleton_self _
  have hOG : outside H⊆G := by
    intro z hz
    by_cases hzu : z∈U
    · exact hG.2 hzu
    · let S := insert z U
      have hc : S.card=3 := by rw [Finset.card_insert_of_notMem hzu,hUc]
      have hs : S⊆outside H := Finset.insert_subset_iff.mpr ⟨hz,hU⟩
      have hnon := equality_off_triple P H hH he hs
      rw [mem_bases] at hnon
      push Not at hnon
      obtain ⟨J,hJ,hSJ⟩ := hnon hc
      have hUJ : U⊆J := fun _ h => hSJ (Finset.mem_insert_of_mem h)
      have e := small_unique P (by decide) U (le_of_eq hUc.symm) G J hG.1 hJ hG.2 hUJ
      exact e ▸ hSJ (Finset.mem_insert_self _ _)
  have hGshape : G=insert x (outside H) := by
    ext y
    constructor
    · intro hy
      by_cases hyH : y∈H
      · have hyy : y∈H∩G := Finset.mem_inter.mpr ⟨hyH,hy⟩
        rw [hx,Finset.mem_singleton] at hyy
        exact Finset.mem_insert.mpr (Or.inl hyy)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hyH⟩))
    · intro hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (Finset.mem_inter.mp hxi).2
      · exact hOG hy
  refine ⟨x,(Finset.mem_inter.mp hxi).1,G,hG.1,hGshape,?_⟩
  intro J hJ hJH hJG
  have hJH' := P.pair_inter J hJ H hH hJH
  have hJG' := P.pair_inter J hJ G hG.1 hJG
  have hJOG := Finset.card_le_card (show J∩outside H⊆J∩G from fun _ h =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,hOG (Finset.mem_inter.mp h).2⟩)
  have hp := inter_outside_card H J
  have hl := P.size_low J hJ
  omega

#print axioms equality_two_lines
end KiwiLean.Wave49_1
