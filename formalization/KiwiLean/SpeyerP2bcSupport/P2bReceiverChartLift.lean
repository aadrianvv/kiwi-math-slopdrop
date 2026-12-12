module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverBackMarked

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem markSubtypeMap_image_marked (F : Set E) (X : Set F) :
    markSubtypeMap F '' markedOldSet X = markedOldSet (Subtype.val '' X) := by
  rw [markedOldSet,markedOldSet,image_insert_eq,image_image,image_image]
  rfl

theorem marked_chartLift_basis {F : Set E} (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C)
    (P : Matroid (Option F)) (pg : P.E=univ)
    (A : Set {X : Set F // C (Subtype.val '' X)})
    (hp : ∀ B,P.IsBase B ↔ (capMarkMatroid (N.comap (Subtype.val : F→E))
      (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F)).IsBase B ∧
        ∀ X∈A,(capMarkMatroid (N.comap (Subtype.val : F→E))
          (fun X=>C (Subtype.val '' X)) (cutOnSubtype_modular N C cut F)).IsBasis
          (B∩markedOldSet X.val) (markedOldSet X.val)) :
    let f : Option F ↪ Option E := ⟨markSubtypeMap F,markSubtypeMap_injective F⟩
    let S := (capMarkMatroid N C cut) ↾ markedOldSet F
    let L := P.mapEmbedding f
    L.E=markedOldSet F ∧ (∀ B,L.IsBase B ↔ S.IsBase B ∧ ∀ X∈A,
      S.IsBasis (B∩markedOldSet (Subtype.val '' X.val)) (markedOldSet (Subtype.val '' X.val))) := by
  intro f S L
  let T := capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
    (cutOnSubtype_modular N C cut F)
  have rg : range f=markedOldSet F := markSubtypeMap_range F
  have lg : L.E=markedOldSet F := by
    change f '' P.E=_
    rw [pg,image_univ,rg]
  have sg : S.E=markedOldSet F := restrict_ground_eq
  have comps : S.comap f = T := by
    have H : (capMarkMatroid N C cut).comap f=T := marked_restriction_eq_comap N C cut F
    rw [←H]
    apply Matroid.ext_indep
    · rw [comap_ground_eq,comap_ground_eq,sg,capMarkMatroid_ground,preimage_univ,←rg]
      exact preimage_range f
    · intro B _
      rw [comap_indep_iff,comap_indep_iff,restrict_indep_iff]
      have h : f '' B⊆markedOldSet F := rg ▸ image_subset_range _ _
      tauto
  have Tmap : T.mapEmbedding f = S := by
    rw [←comps]
    exact map_comap (sg.trans rg.symm).subset f.injective.injOn
  refine ⟨lg,fun B=>?_⟩
  have TB : L.IsBase B ↔ P.IsBase (f ⁻¹' B) ∧ B⊆range f := mapEmbedding_isBase_iff
  have SB : S.IsBase B ↔ T.IsBase (f ⁻¹' B) ∧ B⊆range f := Tmap ▸ mapEmbedding_isBase_iff
  have liftSat (X : Set F) :
      T.IsBasis ((f ⁻¹' B)∩markedOldSet X) (markedOldSet X) ↔
        S.IsBasis (B∩markedOldSet (Subtype.val '' X)) (markedOldSet (Subtype.val '' X)) := by
    have H : f '' markedOldSet X=markedOldSet (Subtype.val '' X) := markSubtypeMap_image_marked F X
    rw [←H,←Tmap,mapEmbedding_isBasis_iff,preimage_inter,f.injective.preimage_image,
      and_iff_left ⟨inter_subset_right,image_subset_range _ _⟩]
  rw [TB,SB,hp (f ⁻¹' B)]
  exact ⟨fun h=>⟨⟨h.1.1,h.2⟩,fun X hx=>(liftSat _).mp (h.1.2 X hx)⟩,
    fun h=>⟨⟨h.1.1,fun X hx=>(liftSat _).mpr (h.2 X hx)⟩,h.1.2⟩⟩

#print axioms marked_chartLift_basis
end KiwiLean.Speyer.Structure.Penultimate
