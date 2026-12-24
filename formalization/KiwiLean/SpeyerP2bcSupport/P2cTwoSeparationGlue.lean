module

public import KiwiLean.SpeyerP2bcSupport.P2cSeriesContraction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped BigOperators Classical Polynomial

variable {E : Type*} [Finite E]

theorem zRank_mapEmbedding_image {D E : Type*} [Finite D] [Finite E]
    (M : Matroid D) (f : D ↪ E) (X : Set D) :
    zRank (M.mapEmbedding f) (f '' X)=zRank M X := by
  obtain ⟨I,hI⟩ := M.exists_isBasis (X∩M.E) Set.inter_subset_right
  have K : f '' (X∩M.E) = (f '' X)∩(M.mapEmbedding f).E := by
    rw [mapEmbedding_ground_eq,Set.image_inter f.injective]
  have hL := zRank_eq_zCard_of_basis (hI.mapEmbedding f)
  have hc : zCard (f '' I)=zCard I := by rw [zCard,zCard,f.injective.encard_image]
  rw [hc,←zRank_eq_zCard_of_basis hI,K] at hL
  simpa only [zRank,Matroid.eRk_inter_ground] using hL

def twoSepIncl (A : Set E) : Option A ↪ Option E :=
  ⟨Option.map Subtype.val,by
    intro x y he
    cases x <;> cases y <;> simp_all [Subtype.ext_iff]⟩

def someEmbed (E : Type*) : E ↪ Option E := ⟨Option.some,@Option.some.inj E⟩

noncomputable def twoSepSide (M : Matroid E) (A B : Set E) : Matroid (Option E) :=
  (fullLossMarkedMatroid M B A).mapEmbedding (twoSepIncl A)

omit [Finite E] in
theorem twoSepIncl_image_old {A X : Set E} (h : X⊆A) :
    twoSepIncl A '' (Option.some '' (Subtype.val ⁻¹' X)) = Option.some '' X := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨some ⟨x,h hx⟩,⟨⟨x,h hx⟩,hx,rfl⟩,rfl⟩

omit [Finite E] in
theorem twoSepIncl_insert (A : Set E) (C : Set (Option A)) :
    twoSepIncl A '' (insert none C)=insert none (twoSepIncl A '' C) := by
  rw [Set.image_insert_eq]
  rfl

theorem twoSepSide_ground (M : Matroid E) (A B : Set E) :
    (twoSepSide M A B).E=insert none (Option.some '' A) := by
  unfold twoSepSide
  rw [mapEmbedding_ground_eq,show (fullLossMarkedMatroid M B A).E=univ from FiniteRankAxioms.matroid_ground _]
  have E' : (univ : Set (Option A))=insert none (Option.some '' (Subtype.val ⁻¹' A)) := by
    ext x; cases x <;> simp
  rw [E',twoSepIncl_insert,twoSepIncl_image_old Subset.rfl]

theorem twoSepSide_old_rank (M : Matroid E) {A B X : Set E} (hX : X⊆A) :
    zRank (twoSepSide M A B) (Option.some '' X)=zRank M X := by
  rw [←twoSepIncl_image_old hX,twoSepSide,zRank_mapEmbedding_image,
    markedOld_rank,Subtype.image_preimage_val,inter_eq_right.mpr hX]

theorem twoSepSide_mark_rank (M : Matroid E) {A B X : Set E} (h : ProperTwoSeparation M A B) (hX : X⊆A) :
    zRank (twoSepSide M A B) (insert none (Option.some '' X))=zRank M X+1-rankLoss M B X := by
  rw [←twoSepIncl_image_old hX,←twoSepIncl_insert,twoSepSide,zRank_mapEmbedding_image]
  have H : Option.some ⁻¹' (insert none (Option.some '' (Subtype.val ⁻¹' X : Set A))) =
        (Subtype.val ⁻¹' X : Set A) := by ext x; simp
  rw [marked_twoSep_rank M h,H,Subtype.image_preimage_val,inter_eq_right.mpr hX,ite_eq_left (mem_insert _ _)]
  ring

theorem twoSepSide_pivot (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B) :
    (twoSepSide M A B).IsNonloop none ∧ ¬(twoSepSide M A B).IsColoop none := by
  let P := twoSepSide M A B
  have H := twoSepSide_mark_rank M h (empty_subset A)
  have h0r : zRank M (∅:Set E)=0 := by simp [zRank]
  rw [image_empty,show insert none (∅ : Set (Option E))={none} by simp,rankLoss_empty,h0r] at H
  have hN : P.IsNonloop none := by
    apply indep_singleton.mp (independent_of_zRank_eq_zCard (M:=P) (X:=({none}:Set (Option E))) ?_)
    simpa [zCard] using H
  refine ⟨hN,?_⟩
  have R := twoSepSide_mark_rank M h (Subset.rfl : A⊆A)
  rw [proper_two_sep_rank_loss_full M h] at R
  have R' := twoSepSide_old_rank M (B:=B) (Subset.rfl : A⊆A)
  have he : zRank P (Option.some '' A)=zRank P P.E := by
    rw [twoSepSide_ground,R',R]
    ring
  obtain ⟨I,hI⟩ := P.exists_isBasis (Option.some '' A) (by rw [twoSepSide_ground]; exact subset_insert _ _)
  have hb : P.IsBase I := zRank_special_base_iff.mpr ⟨hI.indep.subset_ground,
    zRank_eq_zCard_of_basis hI.indep.isBasis_self,(zRank_eq_zCard_of_basis hI).symm.trans he⟩
  intro hc
  obtain ⟨x,hx,H⟩ := hI.subset (isColoop_iff_forall_mem_isBase.mp hc hb)
  cases H

omit [Finite E] in
theorem proper_two_sep_rank_swap (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B) :
    ProperTwoSeparation M B A :=
  ⟨h.1.symm,(union_comm _ _).trans h.2.1,h.2.2.2.1,h.2.2.1,by simpa only [add_comm] using h.2.2.2.2⟩

#print axioms twoSepSide_pivot
end KiwiLean.Speyer.Structure.Cells
