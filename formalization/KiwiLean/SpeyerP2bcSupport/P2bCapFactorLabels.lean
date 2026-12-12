module

public import KiwiLean.SpeyerP2bcSupport.P2bSeriesTopVanish

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def capLeft (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (F : Set E) : Matroid (Option F) :=
  capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
    (cutOnSubtype_modular N C cut F)

noncomputable def capRight (N : Matroid E) (F : Set E) : Matroid (Option (Fᶜ : Set E)) :=
  let Q := (N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)
  capMarkMatroid Q (spansRankCut Q) (spansRankCut_modular Q)

theorem capRight_ground (N : Matroid E) (F : Set E) : (capRight N F).E=univ := rfl
theorem capLeft_ground (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (F : Set E) : (capLeft N C cut F).E=univ := rfl

theorem capLeft_base_card (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) {F : Set E} (hF : C F)
    {U : Set (Option F)} (hU : (capLeft N C cut F).IsBase U) :
    zCard U=zRank N F := by
  have H := card_base_to_rank (capLeft N C cut F) hU
  have K : zRank (N.comap (Subtype.val : F→E)) univ=zRank N F := by
    have e : Subtype.val '' (univ : Set F)=F := by ext i; simp
    rw [zRank,eRk_comap,e,zRank]
  change zCard U=zRank N F
  rw [H,capLeft,capMarkMatroid_ground,capMarkMatroid_rank,markedRank,preimage_univ,K]
  have e : Subtype.val '' (univ : Set F)=F := by ext i; simp
  simp [e,hF]

theorem capLeft_mark_nonloop (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (F : Set E) (hn : ¬C ∅) :
    (liftCapFactor F (capLeft N C cut F)).IsNonloop none := by
  have H : (capLeft N C cut F).Indep {none} := by
    apply (Cells.zRank_eq_zCard_iff _ _).mp
    have e : Option.some ⁻¹' ({none} : Set (Option F))=∅ := by ext i; simp
    rw [capLeft,capMarkMatroid_rank,markedRank,e]
    simp [hn,zRank,zCard]
  have J : (liftCapFactor F (capLeft N C cut F)).Indep
      (optionSubtypeMap F '' ({none} : Set (Option F))) :=
    map_indep_iff.mpr ⟨{none},H,rfl⟩
  have e : optionSubtypeMap F '' ({none} : Set (Option F))=({none}:Set (Option E)) := by simp [optionSubtypeMap]
  exact (e ▸ J).isNonloop

theorem capRight_exterior_rank (N : Matroid E) (hg : N.E=univ) {F D : Set E}
    (hD : D⊆Fᶜ) :
    zRank (liftCapFactor Fᶜ (capRight N F)) (Option.some '' D)=zRank N (F∪D)-zRank N F := by
  let V : Set (↑(Fᶜ : Set E)) := Subtype.val ⁻¹' D
  have e : Subtype.val '' V=D := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro hx; exact ⟨⟨x,hD hx⟩,hx,rfl⟩
  have E' : optionSubtypeMap (Fᶜ : Set E) '' (Option.some '' V)=Option.some '' D := by
    rw [image_image,←e,image_image]
    rfl
  rw [←E']
  have rk : zRank (liftCapFactor Fᶜ (capRight N F))
     (optionSubtypeMap (Fᶜ : Set E) '' (Option.some '' V))=zRank (capRight N F) (Option.some '' V) := by
    unfold liftCapFactor zRank
    rw [eRk_map (capRight N F) _ (capRight_ground N F ▸ subset_univ _)]
  rw [rk,capRight,capMarkMatroid_rank,markedRank,(Option.some_injective _).preimage_image]
  have H := zRank_contract_add N (hg ▸ subset_univ F) (show D⊆N.E\F from fun i hi=>⟨hg ▸ mem_univ i,hD hi⟩)
  rw [union_comm] at H
  simp only [mem_image,Option.some_ne_none, and_false,exists_false, false_and,ite_false,add_zero]
  have K : zRank ((N ／ F).comap (Subtype.val : (Fᶜ : Set E)→E)) V=zRank (N ／ F) D := by
    rw [zRank,eRk_comap,e,zRank]
  rw [K]
  omega

theorem cap_mark_right_score (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) {F : Set E} (hF : C F)
    {U V : Set (Option E)}
    (hU : (liftCapFactor F (capLeft N C cut F)).IsBase U)
    (hV : (liftCapFactor Fᶜ (capRight N F)).IsBase V)
    (hn : ¬(none∈U ∧ none∈V)) :
    capValue (zRank N) (subsetMass (fun i=>baseVector (U∪V) (some i)))
      (baseVector (U∪V) none) F = baseVector V none := by
  classical
  have E₁ : (liftCapFactor F (capLeft N C cut F)).E=insert none (Option.some '' F) :=
    liftCapFactor_ground _ _ (capLeft_ground N C cut F)
  have E₂ : (liftCapFactor Fᶜ (capRight N F)).E=insert none (Option.some '' (Fᶜ : Set E)) :=
    liftCapFactor_ground _ _ (capRight_ground N F)
  have old : (U∪V)∩markedOldSet F=U∪(V∩{none}) := by
    ext x
    have H (h : x∈U) : x∈markedOldSet F := by
      change x∈insert none (Option.some '' F)
      exact E₁ ▸ hU.subset_ground h
    have K (a : x∈V) (b : x∈markedOldSet F) : x∈({none}:Set (Option E)) := by
      have c := E₂ ▸ hV.subset_ground a
      cases x with
      | none => exact mem_singleton _
      | some x =>
        have hx : x∈F := by simpa [markedOldSet] using b
        have nx : x∉F := by simpa using c
        exact (nx hx).elim
    simp only [mem_union,mem_inter_iff]
    tauto
  have dis : Disjoint U (V∩{none}) := by
    refine disjoint_left.mpr fun x hu ⟨hv,hx⟩=>?_
    obtain rfl := mem_singleton_iff.mp hx
    exact hn ⟨hu,hv⟩
  have card : zCard U=zRank N F := by
    obtain ⟨D,hD,rfl⟩ := (map_isBase_iff _ _ _).mp hU
    rw [zCard_ncard,ncard_image_of_injective _ (optionSubtypeMap_injective F),←zCard_ncard]
    exact capLeft_base_card N C cut hF hD
  rw [←markedHyperCut_value]
  change subsetMass (baseVector (U∪V)) (markedOldSet F)-(zRank N F:ℝ)=_
  rw [subsetMass_baseVector,old,zCard_union dis,card,Int.cast_add,add_sub_cancel_left]
  by_cases h : none∈V
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h)]
    simp [baseVector,h,zCard]
  · have H : V∩({none}:Set (Option E))=∅ := by simp [h]
    rw [H]
    simp [baseVector,h,zCard]

theorem cap_nested_active_iff_saturates (N : Matroid E) (C : Set E→Prop)
    (hg : N.E=univ) {F G : Set E} (hFG : F⊆G) (hG : C G)
    {B : Set (Option E)} (hF : F∈oldActiveLabels N C (baseVector B)) :
    G∈oldActiveLabels N C (baseVector B) ↔
      zCard (B∩Option.some '' (G\F))=zRank (liftCapFactor Fᶜ (capRight N F)) (Option.some '' (G\F)) := by
  classical
  let y := baseVector B
  let x (i : E) := y (some i)
  let p := y none
  let v (X : Set E) := capValue (zRank N) (subsetMass x) p X
  have equ : v G=v F ↔ subsetMass x (G\F)=(zRank N G:ℝ)-zRank N F := by
    have H := subsetMass_modular x F (G\F)
    have U : F∪(G\F)=G := by
      ext i
      have h := @hFG i
      simp only [mem_union,mem_sdiff]
      tauto
    rw [Set.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_right,U,show subsetMass x ∅=0 by simp [subsetMass],zero_add] at H
    unfold v capValue
    constructor <;> intro k <;> linarith
  have e : y=withMarkCoordinate x p := by funext j; cases j <;> rfl
  have H : subsetMass x (G\F) = zCard (B∩Option.some '' (G\F)) := by
    have H := subsetMass_baseVector B (Option.some '' (G\F))
    change subsetMass y _=_ at H
    rw [e,subsetMass_withMarkCoordinate,(Option.some_injective E).preimage_image] at H
    simpa using H
  have R := capRight_exterior_rank N hg (show G\F⊆Fᶜ from fun _ h=>h.2)
  have hc : F∪(G\F)=G := by
    ext i
    have h := @hFG i
    simp only [mem_union,mem_sdiff]
    tauto
  rw [hc] at R
  rw [R]
  constructor
  · intro j
    have o : v G=v F := le_antisymm (hF.2 G hG) (j.2 F hF.1)
    have K := equ.mp o
    rw [H] at K
    exact_mod_cast K
  · intro hh
    have H' : subsetMass x (G\F)=(zRank N G:ℝ)-zRank N F := by rw [H,hh,Int.cast_sub]
    have K := equ.mpr H'
    refine ⟨hG,fun D hD=>?_⟩
    change v D≤v G
    rw [K]
    exact hF.2 D hD

#print axioms cap_nested_active_iff_saturates
#print axioms cap_mark_right_score
#print axioms capRight_exterior_rank
#print axioms capLeft_mark_nonloop
end KiwiLean.Speyer.Structure.Penultimate
