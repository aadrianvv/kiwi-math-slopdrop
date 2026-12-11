import KiwiLean.PavingExtremal.Wave49_1Rank3Numeric

namespace KiwiLean.Wave49_1
open scoped BigOperators
variable {E : Type*} [DecidableEq E] [Fintype E]

theorem two_lines_exact (P : Hyperplanes E 3) {H G : Finset E}
    (hH : H∈P.blocks) (hG : G∈P.blocks) {x : E} (hx : x∈H)
    (shape : G=insert x (outside H)) :
    (bases P).card=lineBound H := by
  have hout : outside H⊆G := shape ▸ Finset.subset_insert _ _
  have hs' (S : Finset E) : S=(S∩H) ∪ (S∩outside H) := by
    ext y
    by_cases hy : y∈H <;> simp [outside,hy]
  have hd : Disjoint (singleBasisFamily H) (doubleBasisFamily P H) := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have e := singleFamily_shape H S hs
    have f := doubleFamily_shape P H S ht
    omega
  have hEq : (singleBasisFamily H) ∪ (doubleBasisFamily P H)=bases P := by
    apply Finset.Subset.antisymm (Finset.union_subset (singleFamily_sub P H hH) (doubleFamily_sub P H))
    intro S hS
    obtain ⟨hc,hn⟩ := (mem_bases P _).mp hS
    let T := S∩H
    let U := S∩outside H
    have hcard : T.card+U.card=3 := (inter_outside_card H S).trans hc
    have hT : T.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      apply hn G hG
      rw [hs' S]
      change T∪U⊆G
      rw [h,Finset.empty_union]
      exact Finset.inter_subset_right.trans hout
    have hU : U.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      apply hn H hH
      rw [hs' S]
      change T∪U⊆H
      rw [h,Finset.union_empty]
      exact Finset.inter_subset_right
    have hcT := Finset.card_pos.mpr hT
    have hcU := Finset.card_pos.mpr hU
    by_cases htc : T.card=2
    · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (by omega : U.card=1)
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(y,T),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩)
      · have h : y∈U := by rw [hy]; exact Finset.mem_singleton_self _
        exact (Finset.mem_inter.mp h).2
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,htc⟩
      · rw [hs' S]
        change insert y T=T∪U
        rw [hy,Finset.union_singleton]
    · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (by omega : T.card=1)
      have hyH : y∈H := by
        have h : y∈T := by rw [hy]; exact Finset.mem_singleton_self _
        exact (Finset.mem_inter.mp h).2
      have hi : U.card=2 := by omega
      have hUp : U∈(outside H).powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hi⟩
      have hL := lineOf_data P hi
      have hLG : lineOf P U=G := small_unique P (by decide) U (le_of_eq hi.symm) _ G hL.1 hG hL.2
        (Finset.inter_subset_right.trans hout)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U,hUp,Finset.mem_image.mpr ⟨y,?_ ,?_⟩⟩)
      · refine Finset.mem_sdiff.mpr ⟨hyH,?_⟩
        rw [hLG]
        intro hyp
        apply hn G hG
        rw [hs' S]
        change T∪U⊆G
        rw [hy]
        exact Finset.union_subset (Finset.singleton_subset_iff.mpr hyp) (Finset.inter_subset_right.trans hout)
      · rw [hs' S]
        change insert y U=T∪U
        rw [hy,Finset.singleton_union]
  have hi : H∩G={x} := by
    rw [shape]
    ext y
    have hno : y∈outside H ↔ y∉H := by simp [outside]
    simp [hno]
    constructor
    · rintro ⟨ha,hb|hb⟩
      · exact hb
      · exact (hb ha).elim
    · rintro rfl
      exact ⟨hx,Or.inl rfl⟩
  have countD : (doubleBasisFamily P H).card=(outside H).card.choose 2*(H.card-1) := by
    rw [card_doubleFamily]
    calc
      (∑ U∈(outside H).powersetCard 2,(H \ lineOf P U).card)
        = ∑ U∈(outside H).powersetCard 2,(H.card-1) := by
          apply Finset.sum_congr rfl
          intro U hU
          obtain ⟨hu,huc⟩ := Finset.mem_powersetCard.mp hU
          have hL := lineOf_data P huc
          have hLG := small_unique P (by decide) U (le_of_eq huc.symm) _ G hL.1 hG hL.2
            (hu.trans hout)
          have hs : H \ G = H \ (H∩G) := by ext z; simp
          rw [hLG,hs,Finset.card_sdiff_of_subset Finset.inter_subset_left,hi,Finset.card_singleton]
      _ = _ := by simp
  rw [←hEq,Finset.card_union_of_disjoint hd,card_singleFamily,countD,lineBound]

theorem realize_fixed_line (H : Finset E) (hh : 3≤H.card)
    (hs : 2≤(outside H).card) (hq : (outside H).card+1≤H.card) :
    ∃ P : Hyperplanes E 3, H∈P.blocks ∧
      (∀ F∈P.blocks,F.card≤H.card) ∧ (bases P).card=lineBound H := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<H.card)
  let G := insert x (outside H)
  have hg : G.card=(outside H).card+1 := by
    have hn : x∉outside H := fun h => (Finset.mem_sdiff.mp h).2 hx
    exact Finset.card_insert_of_notMem hn
  have hi : H∩G={x} := by
    ext y
    have hno : y∈outside H ↔ y∉H := by simp [outside]
    simp [G,hno]
    constructor
    · rintro ⟨ha,hb|hb⟩
      · exact hb
      · exact (hb ha).elim
    · rintro rfl
      exact ⟨hx,Or.inl rfl⟩
  have hc := outside_plus_inside H
  let S := ({H,G} : Finset (Finset E))
  have hS (F : Finset E) (hF : F∈S) : F=H ∨ F=G := by simpa [S] using hF
  let P : Hyperplanes E 3 := complete S (by decide) (by omega)
    (fun F hF => by rcases hS F hF with rfl|rfl <;> omega)
    (fun F hF => by rcases hS F hF with rfl|rfl <;> omega)
    (fun F hF J hJ hn => by
      rcases hS F hF with rfl|rfl <;> rcases hS J hJ with rfl|rfl
      · exact (hn rfl).elim
      · rw [hi,Finset.card_singleton]
      · rw [Finset.inter_comm,hi,Finset.card_singleton]
      · exact (hn rfl).elim)
  have hH : H∈P.blocks := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hG : G∈P.blocks := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨P,hH,?_,two_lines_exact P hH hG hx rfl⟩
  intro F hF
  rcases Finset.mem_union.mp hF with h|h
  · rcases hS F h with rfl|rfl <;> omega
  · have he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
    omega

theorem rank3_optimum_attained (hN : 5≤Fintype.card E) :
    ∃ M : Matroid E, PavingInput M 3 ∧
      (matroidBases M).card=(Fintype.card E-1)*(Fintype.card E-3) := by
  have hc : Fintype.card E-2≤(Finset.univ : Finset E).card := by simp
  obtain ⟨H,_,hH⟩ := Finset.exists_subset_card_eq hc
  have hsum := outside_plus_inside H
  obtain ⟨P,_,_,hP⟩ := realize_fixed_line H (by omega) (by omega) (by omega)
  let M := toMatroid P (by decide) (by omega)
  refine ⟨M,toMatroid_paving P (by decide) (by omega),?_⟩
  have he : matroidBases M=bases P := by
    ext B
    exact (mem_matroidBases M B).trans (isBase_toMatroid P (by decide) (by omega) B)
  rw [he,hP]
  have hl := line_bound_times H (by omega) (by omega)
  rw [show (outside H).card=2 by omega,show H.card-1=Fintype.card E-3 by omega] at hl
  rw [mul_assoc,mul_comm (Fintype.card E-3)] at hl
  omega

#print axioms two_lines_exact
#print axioms realize_fixed_line
#print axioms rank3_optimum_attained
end KiwiLean.Wave49_1
