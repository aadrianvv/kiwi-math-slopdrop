module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem alwaysSaturated_mapEmbedding_image {F : Type} [Fintype F] (M : Matroid F)
    (f : F ↪ E) (D : Set F) :
    alwaysSaturated (M.mapEmbedding f) (f '' D) ↔ alwaysSaturated M D := by
  constructor
  · intro h
    have hg : D⊆M.E := by
      intro i hi
      obtain ⟨j,hj,e⟩ := h.1 (mem_image_of_mem f hi)
      exact f.injective e ▸ hj
    refine ⟨hg,fun B hB=>?_⟩
    have H := h.2 _ (hB.mapEmbedding f)
    rw [←Set.image_inter f.injective,mapEmbedding_isBasis_iff,f.injective.preimage_image,
      f.injective.preimage_image] at H
    exact H.1
  · intro h
    refine ⟨image_mono h.1,fun B hB=>?_⟩
    obtain ⟨L,hL,rfl⟩ := (map_isBase_iff M f f.injective.injOn).mp hB
    rw [←Set.image_inter f.injective]
    exact (h.2 L hL).mapEmbedding f

theorem alwaysSaturated_disjointSum_rank (L R : Matroid E) (hd : Disjoint L.E R.E)
    {D : Set E} (h : alwaysSaturated (L.disjointSum R hd) D) :
    zRank (L.disjointSum R hd) D=zRank L (D∩L.E)+zRank R (D∩R.E) := by
  obtain ⟨A,hA⟩ := L.exists_isBase
  obtain ⟨B,hB⟩ := R.exists_isBase
  have K := h.2 _ (base_disjointSum_union_explicit L R hd hA hB)
  obtain ⟨hl,hr⟩ := saturated_disjointSum_parts L R hd h
  rw [zRank_eq_zCard_of_basis K,zRank_eq_zCard_of_basis (hl.2 A hA),
    zRank_eq_zCard_of_basis (hr.2 B hB)]
  rw [←zCard_union (hd.mono (inter_subset_right.trans inter_subset_right :
      A∩(D∩L.E)⊆L.E) (inter_subset_right.trans inter_subset_right : B∩(D∩R.E)⊆R.E))]
  congr 1
  ext x
  have A' : x∈A→x∈L.E := fun h=>hA.subset_ground h
  have B' : x∈B→x∈R.E := fun h=>hB.subset_ground h
  simp only [mem_union,mem_inter_iff]
  tauto

theorem lifted_sender_pure_and_mixed_defect (N : Matroid E) (hg : N.E=univ) (F : Set E)
    (P : Matroid (Option F))
    (conn : CircuitConnected (freeMarked (N.comap (Subtype.val : F→E))))
    {y : Option F→ℝ} (hy : y∈intrinsicInterior ℝ
      (matroidBasePolytope (freeMarked (N.comap (Subtype.val : F→E)))))
    (hyp : y∈matroidBasePolytope P)
    (pureStrict : ∀ X : Set E, X.Nonempty → alwaysSaturated (N ／ F) X →
      zRank (N ／ F) X < zRank N X)
    (Y : Set (Option F)) (X : Set E)
    (hY : alwaysSaturated P Y) (hX : alwaysSaturated (N ／ F) X)
    (yne : Y≠univ) (ne : (markSubtypeMap F '' Y∪Option.some '' X).Nonempty) :
    zRank P Y+zRank (N ／ F) X <
      zRank (freeMarked N) (markSubtypeMap F '' Y∪Option.some '' X) := by
  by_cases hn : Y.Nonempty
  · have fG : (freeMarked (N.comap (Subtype.val : F→E))).E=univ :=
      capMarkMatroid_ground _ _ _
    have c : ((freeMarked (N.comap (Subtype.val : F→E))).E\Y).Nonempty := by
      rw [fG]
      exact Set.nonempty_iff_ne_empty.mpr (fun h=>yne ((subset_univ Y).antisymm (sdiff_eq_empty.mp h)))
    have L := interior_cell_constant_rank_defect _ P conn hy hyp (fG ▸ subset_univ _) hn c hY.2
    have xF : X⊆Fᶜ := by
      have h := hX.1
      rwa [contract_ground,hg,←compl_eq_univ_sdiff] at h
    have S : zRank P Y+zRank (N ／ F) X <
        zRank (freeMarked (N.comap (Subtype.val : F→E))) Y+zRank (N ／ F) X := by omega
    exact S.trans_le (freeMarked_forward_rank_ge N hg F Y X xF)
  · have e := not_nonempty_iff_eq_empty.mp hn
    have xne : X.Nonempty := by
      rw [e,image_empty,empty_union,Set.image_nonempty] at ne
      exact ne
    rw [e,image_empty,empty_union,freeMarked,capMarkMatroid_rank,markedRank,(Option.some_injective E).preimage_image]
    have K := pureStrict X xne hX
    simpa [zRank,spansRankCut] using K

#print axioms lifted_sender_pure_and_mixed_defect
end KiwiLean.Speyer.Structure.Penultimate
