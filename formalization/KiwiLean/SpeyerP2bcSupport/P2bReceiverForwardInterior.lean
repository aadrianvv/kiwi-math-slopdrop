module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardRankParts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem sender_lift_intrinsic (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (hg : N.E=univ) {F : Set E} (hF : C F)
    (P : Matroid (Option F)) (pg : P.E=univ)
    (conn : CircuitConnected (freeMarked (N.comap (Subtype.val : F→E))))
    {y : Option F→ℝ} (hy : y∈intrinsicInterior ℝ
      (matroidBasePolytope (freeMarked (N.comap (Subtype.val : F→E)))))
    (hyp : y∈matroidBasePolytope P)
    (pureStrict : ∀ X : Set E, X.Nonempty → alwaysSaturated (N ／ F) X →
      zRank (N ／ F) X < zRank N X) :
    let f : Option F ↪ Option E := ⟨markSubtypeMap F,markSubtypeMap_injective F⟩
    let L := P.mapEmbedding f
    let R := (N ／ F).mapEmbedding (oldEmbed : E ↪ Option E)
    ∀ (hd : Disjoint L.E R.E),
      let Q := L.disjointSum R hd
      cleanGround Q →
      matroidBasePolytope Q ⊆ matroidBasePolytope (capMarkMatroid N C cut) →
      matroidBasePolytope Q ⊆ matroidBasePolytope (freeMarked N) →
      intrinsicInterior ℝ (matroidBasePolytope Q) ⊆
        intrinsicInterior ℝ (matroidBasePolytope (freeMarked N)) := by
  intro f L R hd Q hClean subS sub x hx
  let S := capMarkMatroid N C cut
  let T := freeMarked N
  have lg : L.E=markedOldSet F := by
    change f '' P.E=_
    rw [pg,image_univ]
    exact markSubtypeMap_range F
  have rg : R.E=(markedOldSet F)ᶜ := by
    change Option.some '' (N ／ F).E=_
    rw [contract_ground,hg,marked_old_complement_image,compl_eq_univ_sdiff]
  have qg : Q.E=univ := by rw [disjointSum_ground_eq,lg,rg,union_compl_self]
  have tg : T.E=univ := capMarkMatroid_ground _ _ _
  apply interior_weak_matroid_rank_criterion T Q tg qg sub hx
  intro Z hne hneq zSat
  have sat : alwaysSaturated Q Z := ⟨qg ▸ subset_univ _,zSat⟩
  let Y : Set (Option F) := f ⁻¹' (Z∩L.E)
  let X : Set E := Option.some ⁻¹' (Z∩R.E)
  have fY : f '' Y=Z∩L.E := by
    have H : L.E=range f := by change f '' P.E=_; rw [pg,image_univ]
    exact image_preimage_eq_of_subset (H ▸ inter_subset_right)
  have sX : Option.some '' X=Z∩R.E := by
    refine image_preimage_eq_of_subset ?_
    rw [rg,marked_old_complement_image]
    exact inter_subset_right.trans (image_subset_range _ _)
  have whole : markSubtypeMap F '' Y∪Option.some '' X=Z := by
    change (f '' Y)∪(Option.some '' X)=Z
    have E' : L.E∪R.E=univ := (show Q.E=L.E∪R.E from disjointSum_ground_eq).symm.trans qg
    rw [fY,sX,←inter_union_distrib_left,E',inter_univ]
  by_cases hY : Y=univ
  · have FZ : markedOldSet F⊆Z := by
      have H : range f=Z∩L.E := by rwa [hY,image_univ] at fY
      have er : range f=markedOldSet F := markSubtypeMap_range F
      rw [←er,H]
      exact inter_subset_left
    have no : none∈Z := FZ (mem_insert _ _)
    let W := Option.some ⁻¹' Z
    have CW : C W := cut.up (fun i hi=>FZ (mem_insert_of_mem _ (mem_image_of_mem _ hi))) hF
    by_cases hw : spansRankCut N W
    · have hT : zRank T Z=zRank T T.E := by
        change zRank (capMarkMatroid N _ _) Z=zRank (capMarkMatroid N _ _) T.E
        rw [tg,capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank,preimage_univ]
        have e : zRank N (Option.some ⁻¹' Z)=zRank N univ := hw
        simp [no,spansRankCut,e]
      have ht : zRank Q Q.E=zRank T T.E := by
        obtain ⟨B,hB⟩ := Q.exists_isBase
        have A := baseVector_mem_polytope_iff.mp (sub (baseVector_mem_polytope_iff.mpr hB))
        exact (card_base_to_rank Q hB).symm.trans (card_base_to_rank T A)
      rw [hT,←ht]
      exact clean_saturated_proper_rank_lt Q hClean (qg.symm ▸ (subset_univ Z).ssubset_of_ne hneq) zSat
    · have ht : zRank T Z=zRank N W+1 := by
        change zRank (capMarkMatroid N _ _) Z=_
        rw [capMarkMatroid_rank,markedRank]
        simp [no,show ¬spansRankCut N (Option.some ⁻¹' Z) from hw,W]
      have hs : zRank S Z=zRank N W := by
        rw [capMarkMatroid_rank,markedRank]
        simp [show C (Option.some ⁻¹' Z) from CW,W]
      have B := basePolytope_subset_rank Q S subS (qg ▸ subset_univ Z)
      change zRank Q Z≤zRank S Z at B
      omega
  · obtain ⟨sl,sr⟩ := saturated_disjointSum_parts L R hd sat
    rw [←fY] at sl
    rw [←sX] at sr
    have py := (alwaysSaturated_mapEmbedding_image P f Y).mp sl
    have ex := (alwaysSaturated_mapEmbedding_image (N ／ F) oldEmbed X).mp sr
    have rank := alwaysSaturated_disjointSum_rank L R hd sat
    rw [←fY,←sX] at rank
    change zRank Q Z=zRank (P.mapEmbedding f) (f '' Y)+
      zRank ((N ／ F).mapEmbedding oldEmbed) (oldEmbed '' X) at rank
    rw [zRank_mapEmbedding_image,zRank_mapEmbedding_image] at rank
    have K := lifted_sender_pure_and_mixed_defect N hg F P conn hy hyp pureStrict Y X py ex
      hY (whole.symm ▸ hne)
    rw [whole,←rank] at K
    exact K

#print axioms sender_lift_intrinsic
end KiwiLean.Speyer.Structure.Penultimate
