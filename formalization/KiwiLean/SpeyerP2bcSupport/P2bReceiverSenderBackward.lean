module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverSenderForward

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem sender_restrict_exact_closed_cell (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C)
    (F : {G : Set E // C G}) (A : Set {G : Set E // C G}) (hF : F∈A)
    (L : Matroid (Option E)) (hL : L.E=markedOldSet F.val)
    (hB : ∀ B,L.IsBase B ↔ ((capMarkMatroid N C cut) ↾ markedOldSet F.val).IsBase B ∧
      ∀ G∈A, G.val⊆F.val → ((capMarkMatroid N C cut) ↾ markedOldSet F.val).IsBasis
        (B∩markedOldSet G.val) (markedOldSet G.val)) :
    let N' := N.comap (Subtype.val : F.val→E)
    let L' := L.comap (markSubtypeMap F.val)
    let A' : Set {X : Set F.val // C (Subtype.val '' X)} :=
      {X | (⟨Subtype.val '' X.val,X.property⟩ : {G : Set E // C G})∈A}
    L'.E=univ ∧ matroidBasePolytope L' =
      closedActiveFace (matroidBasePolytope (freeMarked N'))
        (fun X : {X : Set F.val // C (Subtype.val '' X)} => freeMarkedHyperCut N' X.val) A' := by
  intro N' L' A'
  let S := capMarkMatroid N C cut
  let R := S ↾ markedOldSet F.val
  let f : Option F.val ↪ Option E := ⟨markSubtypeMap F.val,markSubtypeMap_injective F.val⟩
  let T := capMarkMatroid N' (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F.val)
  have rg : range f=markedOldSet F.val := markSubtypeMap_range F.val
  have lg : L'.E=univ := by
    change f ⁻¹' L.E=univ
    rw [hL,←rg,preimage_range]
  have sg : R.E=markedOldSet F.val := restrict_ground_eq
  have comps : R.comap f = T := by
    have H : S.comap f=T := marked_restriction_eq_comap N C cut F.val
    rw [←H]
    apply Matroid.ext_indep
    · rw [comap_ground_eq,comap_ground_eq,sg,capMarkMatroid_ground,preimage_univ,←rg]
      exact preimage_range f
    · intro B _
      rw [comap_indep_iff,comap_indep_iff,restrict_indep_iff]
      have h : f '' B⊆markedOldSet F.val := rg ▸ image_subset_range _ _
      tauto
  have baseChart (M : Matroid (Option E)) (hg : M.E=range f) (B : Set (Option F.val)) :
      (M.comap f).IsBase B ↔ M.IsBase (f '' B) := by
    rw [comap_isBase_iff,image_preimage_eq_of_subset hg.le,isBasis_ground_iff]
    exact ⟨fun h=>h.1,fun h=>⟨h,f.injective.injOn,image_subset_iff.mp h.subset_ground⟩⟩
  have hAll : C (Subtype.val '' (univ : Set F.val)) :=
    (mark_subtype_image_univ F.val).symm ▸ F.property
  have hu : (⟨univ,hAll⟩ : {X : Set F.val // C (Subtype.val '' X)})∈A' := by
    change (⟨Subtype.val '' (univ : Set F.val),hAll⟩ : {G : Set E // C G})∈A
    have K : (⟨Subtype.val '' (univ : Set F.val),hAll⟩ : {G : Set E // C G})=F :=
      Subtype.ext (mark_subtype_image_univ F.val)
    rwa [K]
  refine ⟨lg,lift_marked_active_closed_face N' (fun X=>C (Subtype.val '' X))
    (cutOnSubtype_modular N C cut F.val) hAll A' hu L' lg (fun B=>?_ )⟩
  change (L.comap f).IsBase B ↔ T.IsBase B ∧ _
  rw [baseChart L (hL.trans rg.symm),hB,←comps,baseChart R (sg.trans rg.symm)]
  apply and_congr_right
  intro _
  have Sat (X : Set F.val) :
      T.IsBasis (B∩markedOldSet X) (markedOldSet X) ↔
        R.IsBasis ((f '' B)∩markedOldSet (Subtype.val '' X)) (markedOldSet (Subtype.val '' X)) := by
    have I : f '' markedOldSet X=markedOldSet (Subtype.val '' X) := markSubtypeMap_image_marked F.val X
    rw [←comps,comap_isBasis_iff,Set.image_inter f.injective,I]
    exact ⟨fun h=>h.1,fun h=>⟨h,f.injective.injOn,inter_subset_right⟩⟩
  constructor
  · intro H X hX
    exact (Sat X.val).mpr (H ⟨_,X.property⟩ hX (by rintro i ⟨j,_,rfl⟩; exact j.property))
  · intro H G hG hGF
    let X : Set F.val := Subtype.val ⁻¹' G.val
    have GG : Subtype.val '' X=G.val :=
      image_preimage_eq_of_subset (by simpa using hGF)
    let Y : {X : Set F.val // C (Subtype.val '' X)} := ⟨X,GG.symm ▸ G.property⟩
    have yA : Y∈A' := by
      change (⟨_,Y.property⟩ : {G : Set E // C G})∈A
      have E' : (⟨Subtype.val '' X,Y.property⟩ : {G : Set E // C G})=G := Subtype.ext GG
      exact E'.symm ▸ hG
    have K := (Sat X).mp (H Y yA)
    rwa [GG] at K

#print axioms sender_restrict_exact_closed_cell
end KiwiLean.Speyer.Structure.Penultimate
