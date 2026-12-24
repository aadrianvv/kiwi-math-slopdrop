module

public import KiwiLean.SpeyerP2bcSupport.P2cTwoSeparationGlue

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical Polynomial
variable {E : Type*} [Finite E]

theorem zRank_eq_zCard_iff (M : Matroid E) (X : Set E) :
    zRank M X=zCard X ↔ M.Indep X :=
  ⟨independent_of_zRank_eq_zCard,fun h=> zRank_eq_zCard_of_basis h.isBasis_self⟩

omit [Finite E] in
theorem some_image_zCard (X : Set E) : zCard (Option.some '' X)=zCard X := by
  unfold zCard
  change (((someEmbed E : E → Option E) '' X).encard.toNat:ℤ)=_
  rw [(someEmbed E).injective.encard_image]

theorem twoSepSide_old_indep (M : Matroid E) {A B X : Set E} (hX : X⊆A) :
    (twoSepSide M A B).Indep (Option.some '' X) ↔ M.Indep X := by
  rw [←zRank_eq_zCard_iff,←zRank_eq_zCard_iff,twoSepSide_old_rank M hX,some_image_zCard]

theorem twoSepSide_mark_indep (M : Matroid E) {A B X : Set E} (h : ProperTwoSeparation M A B) (hX : X⊆A) :
    (twoSepSide M A B).Indep (insert none (Option.some '' X)) ↔ M.Indep X ∧ rankLoss M B X=0 := by
  have ha : none ∉ Option.some '' X := by rintro ⟨_,_,h⟩; cases h
  have hL : 0 ≤ rankLoss M B X := sideLoss_nonneg M (h.1.mono_left hX)
  have hc : zRank M X≤ zCard X := (matroid_zRank_finite_axioms M).card_le X
  rw [←zRank_eq_zCard_iff,←zRank_eq_zCard_iff,twoSepSide_mark_rank M h hX,zCard_insert ha,
    some_image_zCard]
  constructor
  · intro H; exact ⟨by omega,by omega⟩
  · rintro ⟨rfl',h'⟩; omega

theorem proper_two_sep_indep_partition (M : Matroid E) {A B X Y : Set E}
    (h : ProperTwoSeparation M A B) (hX : X⊆A) (hY : Y⊆B) :
    M.Indep (X∪Y) ↔ M.Indep X ∧ M.Indep Y ∧
      (rankLoss M B X=0 ∨ rankLoss M A Y=0) := by
  have H := proper_two_sep_rank_loss M h hX hY
  have hL : 0 ≤ rankLoss M B X ∧ rankLoss M B X≤1 := H.1
  have hR : 0 ≤ rankLoss M A Y ∧ rankLoss M A Y≤1 := by
    have H' := H.2.1
    rw [sideLoss_comm M A Y] at H'
    exact H'
  have he : sideLoss M X Y=if rankLoss M B X=1 ∧ rankLoss M A Y=1 then 1 else 0 := by
    rw [H.2.2,sideLoss_comm M A Y]
    rfl
  constructor
  · intro hh
    have ha := hh.subset subset_union_left
    have hb := hh.subset subset_union_right
    have hl := (zRank_eq_zCard_iff M X).mpr ha
    have hr := (zRank_eq_zCard_iff M Y).mpr hb
    have hxy := (zRank_eq_zCard_iff M (X∪Y)).mpr hh
    rw [zCard_union (h.1.mono hX hY)] at hxy
    have h0 : sideLoss M X Y=0 := by unfold sideLoss; omega
    by_cases hL0 : rankLoss M B X=0
    · exact ⟨ha,hb,.inl hL0⟩
    · have hL1 : rankLoss M B X=1 := by have H := hL.1; have H' := hL.2; omega
      have hR0 : rankLoss M A Y=0 := by
        by_contra hn
        have hR1 : rankLoss M A Y=1 := by have H := hR.1; have H' := hR.2; omega
        simp [hL1,hR1,h0] at he
      exact ⟨ha,hb,.inr hR0⟩
  · rintro ⟨ha,hb,h0⟩
    have hl := (zRank_eq_zCard_iff M X).mpr ha
    have hr := (zRank_eq_zCard_iff M Y).mpr hb
    have hz : sideLoss M X Y=0 := by rcases h0 with e|e <;> simpa [e] using he
    apply independent_of_zRank_eq_zCard
    rw [zCard_union (h.1.mono hX hY)]
    unfold sideLoss at hz
    omega

theorem twoSep_side_intersection (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B) :
    (twoSepSide M A B).E∩(twoSepSide M B A).E={(none : Option E)} := by
  rw [twoSepSide_ground,twoSepSide_ground]
  ext x
  cases x with
  | none => simp
  | some e =>
    have H (ha : e∈A) (hb : e∈B) : False := (Set.disjoint_left.mp h.1) ha hb
    simpa using H

set_option maxHeartbeats 1000000 in
theorem actual_twoSep_gluing (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B) :
    let L := twoSepSide M A B
    let R := twoSepSide M B A
    (seriesJoin L R none (twoSep_side_intersection M h) (twoSepSide_pivot M h).2
      (twoSepSide_pivot M (proper_two_sep_rank_swap M h)).2) ／ {none} =
        M.mapEmbedding (someEmbed E) := by
  let L := twoSepSide M A B
  let R := twoSepSide M B A
  let S := seriesJoin L R none (twoSep_side_intersection M h) (twoSepSide_pivot M h).2
      (twoSepSide_pivot M (proper_two_sep_rank_swap M h)).2
  change (S ／ {none})=_
  have hS : S.E=insert none (Option.some '' M.E) := by
    dsimp only [S]
    rw [seriesJoin_ground,twoSepSide_ground,twoSepSide_ground,←h.2.1,Set.image_union]
    ext x
    simp only [mem_insert_iff,mem_union]
    tauto
  have hG : (S ／ {none}).E=Option.some '' M.E := by
    rw [contract_ground,hS]
    have H : none∉Option.some '' M.E := by rintro ⟨_,_,h⟩; cases h
    ext x
    simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff]
    by_cases hx : x=none <;> simp_all
  apply Matroid.ext_indep (hG.trans (mapEmbedding_ground_eq M (someEmbed E)).symm)
  intro W hW
  rw [hG] at hW
  let Z : Set E := Option.some ⁻¹' W
  let X := Z∩A
  let Y := Z∩B
  have hZg : Z⊆M.E := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hW hx
    exact (Option.some.inj hy') ▸ hy
  have hXY : X∪Y=Z := by rw [←inter_union_distrib_left,h.2.1,inter_eq_left.mpr hZg]
  have hw : Option.some '' (X∪Y)=W := by
    rw [hXY,Set.image_preimage_eq_iff]
    exact hW.trans (image_subset_range _ _)
  have hs := seriesJoin_pivot_nonloop L R none (twoSep_side_intersection M h) (twoSepSide_pivot M h).2
    (twoSepSide_pivot M (proper_two_sep_rank_swap M h)).2 (twoSepSide_pivot M h).1
  rw [←hw,Set.image_union]
  have hXa : X⊆A := inter_subset_right
  have hYb : Y⊆B := inter_subset_right
  have hXX : Option.some '' X⊆L.E\{none} := by
    rintro _ ⟨x,hx,rfl⟩
    rw [twoSepSide_ground]
    exact ⟨mem_insert_of_mem _ ⟨x,hXa hx,rfl⟩,by simp⟩
  have hYY : Option.some '' Y⊆R.E\{none} := by
    rintro _ ⟨x,hx,rfl⟩
    rw [twoSepSide_ground]
    exact ⟨mem_insert_of_mem _ ⟨x,hYb hx,rfl⟩,by simp⟩
  rw [seriesJoin_contract_indep_partition L R none _ _ _ hs hXX hYY]
  rw [twoSepSide_mark_indep M h hXa,twoSepSide_old_indep M hYb,twoSepSide_old_indep M hXa,
    twoSepSide_mark_indep M (proper_two_sep_rank_swap M h) hYb]
  rw [←Set.image_union]
  rw [show (Option.some '' (X∪Y))=((someEmbed E : E → Option E) '' (X∪Y)) from rfl,
    Matroid.mapEmbedding_indep_iff,Set.preimage_image_eq _ (someEmbed E).injective]
  have Hr : ((someEmbed E : E → Option E) '' (X∪Y)) ⊆ Set.range (someEmbed E) := image_subset_range _ _
  rw [and_iff_left Hr,proper_two_sep_indep_partition M h hXa hYb]
  tauto

#print axioms actual_twoSep_gluing
end KiwiLean.Speyer.Structure.Cells
