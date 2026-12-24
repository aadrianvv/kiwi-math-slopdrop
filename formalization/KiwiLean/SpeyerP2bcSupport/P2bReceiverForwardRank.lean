module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardSaturation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem freeMarked_forward_rank_ge (N : Matroid E) (hg : N.E=univ) (F : Set E)
    (Y : Set (Option F)) (D : Set E) (hD : D⊆Fᶜ) :
    zRank (freeMarked (N.comap (Subtype.val : F→E))) Y + zRank (N ／ F) D ≤
      zRank (freeMarked N) (markSubtypeMap F '' Y ∪ Option.some '' D) := by
  let U := Subtype.val '' (Option.some ⁻¹' Y)
  let N' := N.comap (Subtype.val : F→E)
  have UF : U⊆F := by rintro x ⟨i,_,rfl⟩; exact i.property
  have B : D⊆N.E\F := by rw [hg,←compl_eq_univ_sdiff]; exact hD
  have Z := receiver_exterior_rank_ge N (hg ▸ subset_univ F) UF B
  have E' : Option.some ⁻¹' (markSubtypeMap F '' Y ∪ Option.some '' D)=U∪D := by
    rw [preimage_union,(markSubtypeMap_preimages F Y).1,(Option.some_injective E).preimage_image]
  have En : none∈markSubtypeMap F '' Y ∪ Option.some '' D ↔ none∈Y := by
    rw [mem_union,(markSubtypeMap_preimages F Y).2]; simp
  have r : zRank N' (Option.some ⁻¹' Y)=zRank N U := by simp [N',U,zRank]
  have rf : zRank N' univ=zRank N F := by
    change zRank (N.comap (Subtype.val : F→E)) univ=zRank N F
    rw [zRank,zRank,eRk_comap,mark_subtype_image_univ]
  rw [freeMarked,freeMarked,capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank,
    E',En,spansRankCut,spansRankCut,r,rf]
  have EQ := zRank_contract_add N (hg ▸ subset_univ F) (Subset.rfl : N.E\F⊆N.E\F)
  rw [sdiff_union_of_subset (hg ▸ subset_univ F)] at EQ
  have E'' : zRank (N ／ F) D≤zRank (N ／ F) (N.E\F) := zRank_mono _ B
  have rUF := zRank_mono N UF
  rw [hg] at EQ E''
  by_cases h : none∈Y
  · simp only [h,true_and]
    split_ifs with a b <;> omega
  · simp [h]
    omega

#print axioms freeMarked_forward_rank_ge
end KiwiLean.Speyer.Structure.Penultimate
