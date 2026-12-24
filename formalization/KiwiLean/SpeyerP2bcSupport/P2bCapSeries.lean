module

public import KiwiLean.SpeyerP2bcSupport.P2bCapHull
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesConstruction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical

variable {E : Type*}

def optionSubtypeMap (F : Set E) : Option F→Option E := Option.map Subtype.val

theorem optionSubtypeMap_injective (F : Set E) : Function.Injective (optionSubtypeMap F) := by
  intro x y h
  cases x <;> cases y <;> simp [optionSubtypeMap] at h ⊢
  exact Subtype.ext h

theorem none_mem_optionSubtypeMap_image (F : Set E) (X : Set (Option F)) :
    none∈optionSubtypeMap F '' X ↔ none∈X := by
  have H := (optionSubtypeMap_injective F).mem_set_image (s:=X) (a:=none)
  exact H

theorem optionSubtypeMap_range (F : Set E) :
    Set.range (optionSubtypeMap F)=insert none (Option.some '' F) := by
  ext e
  cases e with
  | none => exact ⟨fun _=>mem_insert _ _,fun _=>⟨none,rfl⟩⟩
  | some i =>
    constructor
    · rintro ⟨j,h⟩
      cases j with
      | none => simp [optionSubtypeMap] at h
      | some v =>
        have e : v.val=i := Option.some.inj h
        exact mem_insert_of_mem _ ⟨i,e ▸ v.property,rfl⟩
    · intro h
      have hh : i∈F := by simpa using h
      exact ⟨some ⟨i,hh⟩,rfl⟩

noncomputable def liftCapFactor (F : Set E) (S : Matroid (Option F)) : Matroid (Option E) :=
  S.map (optionSubtypeMap F) (optionSubtypeMap_injective F).injOn

theorem liftCapFactor_ground (F : Set E) (S : Matroid (Option F)) (h : S.E=univ) :
    (liftCapFactor F S).E=insert none (Option.some '' F) := by
  rw [liftCapFactor,map_ground,h,image_univ,optionSubtypeMap_range]

theorem liftCapFactor_notColoop (F : Set E) (S : Matroid (Option F))
    (h : ¬S.IsColoop none) : ¬(liftCapFactor F S).IsColoop none := by
  obtain ⟨B,hB,hno⟩ := exists_base_avoiding h
  intro hf
  have H : (liftCapFactor F S).IsBase (optionSubtypeMap F '' B) :=
    (map_isBase_iff _ _ _).mpr ⟨B,hB,rfl⟩
  exact hno ((none_mem_optionSubtypeMap_image F B).mp (hf.mem_of_isBase H))

theorem liftCapFactor_disjointExceptMark (F : Set E) (S : Matroid (Option F))
    (T : Matroid (Option (Fᶜ : Set E))) (hS : S.E=univ) (hT : T.E=univ) :
    (liftCapFactor F S).E∩(liftCapFactor Fᶜ T).E={none} := by
  rw [liftCapFactor_ground F S hS,liftCapFactor_ground _ T hT]
  ext i
  cases i <;> simp

theorem capCoordinateInclusion_baseVector (F : Set E) (B : Set (Option F)) :
    capCoordinateInclusion F (baseVector B)=baseVector (optionSubtypeMap F '' B) := by
  classical
  funext i
  cases i with
  | none =>
    change (if none∈B then 1 else 0) = (if none∈optionSubtypeMap F '' B then 1 else 0)
    rw [none_mem_optionSubtypeMap_image]
  | some e =>
    by_cases h : e∈F
    · have H : some e ∈ optionSubtypeMap F '' B ↔ some ⟨e,h⟩∈B :=
        by
          change optionSubtypeMap F (some ⟨e,h⟩) ∈ optionSubtypeMap F '' B ↔ _
          exact (optionSubtypeMap_injective F).mem_set_image
      simp [capCoordinateInclusion,h,baseVector,H]
    · have H : some e∉optionSubtypeMap F '' B := by
        intro he
        have K := (image_subset_range _ _ ) he
        rw [optionSubtypeMap_range] at K
        exact h (by simpa using K)
      simp [capCoordinateInclusion,h,baseVector,H]

theorem baseVector_union_of_disjoint {E : Type*} {A B : Set E} (h : Disjoint A B) :
    baseVector A+baseVector B=baseVector (A∪B) := by
  classical
  funext x
  have K := (disjoint_left.mp h : ∀ ⦃a⦄, a∈A→a∉B) (a:=x)
  by_cases a : x∈A <;> by_cases b : x∈B <;> simp_all [baseVector]

theorem eligibleCapVertices_eq_series_vertices [Finite E] (F : Set E)
    (S : Matroid (Option F)) (T : Matroid (Option (Fᶜ : Set E)))
    (hS : S.E=univ) (hT : T.E=univ)
    (hnS : ¬S.IsColoop none) (hnT : ¬T.IsColoop none) :
    eligibleCapVertices F S T =
      matroidBaseVertices (seriesJoin (liftCapFactor F S) (liftCapFactor Fᶜ T) none
        (liftCapFactor_disjointExceptMark F S T hS hT)
        (liftCapFactor_notColoop F S hnS) (liftCapFactor_notColoop Fᶜ T hnT)) := by
  classical
  let L := liftCapFactor F S
  let R := liftCapFactor Fᶜ T
  have hLR : L.E∩R.E={none} := liftCapFactor_disjointExceptMark F S T hS hT
  let M := seriesJoin L R none hLR (liftCapFactor_notColoop F S hnS) (liftCapFactor_notColoop Fᶜ T hnT)
  have both (X : Set (Option F)) (Y : Set (Option (Fᶜ : Set E))) (hX : S.IsBase X) (hY : T.IsBase Y)
      (hn : ¬(none∈X ∧ none∈Y)) :
      M.IsBase (optionSubtypeMap F '' X ∪ optionSubtypeMap Fᶜ '' Y) ∧
      baseVector (optionSubtypeMap F '' X ∪ optionSubtypeMap Fᶜ '' Y) =
        capCoordinateInclusion F (baseVector X) + capCoordinateInclusion Fᶜ (baseVector Y) := by
    have Hx : L.IsBase (optionSubtypeMap F '' X) := (map_isBase_iff _ _ _).mpr ⟨X,hX,rfl⟩
    have Hy : R.IsBase (optionSubtypeMap Fᶜ '' Y) := (map_isBase_iff _ _ _).mpr ⟨Y,hY,rfl⟩
    have n : ¬(none∈optionSubtypeMap F '' X ∧ none∈optionSubtypeMap Fᶜ '' Y) := by
      simpa only [none_mem_optionSubtypeMap_image] using hn
    refine ⟨(seriesJoin_base _ _ _ _ _ _ _).mpr ⟨_,_,Hx,Hy,n,rfl⟩,?_⟩
    rw [capCoordinateInclusion_baseVector,capCoordinateInclusion_baseVector]
    symm
    apply baseVector_union_of_disjoint
    refine disjoint_left.mpr fun e he hye=>?_
    have eq := series_overlap hLR Hx Hy he hye
    exact n ⟨eq ▸ he,eq ▸ hye⟩
  change _=matroidBaseVertices M
  ext z
  constructor
  · rintro ⟨X,Y,hX,hY,hn,eq⟩
    have H := both X Y hX hY hn
    exact ⟨_,H.1,H.2.trans eq.symm⟩
  · rintro ⟨K,hK,rfl⟩
    change M.IsBase K at hK
    obtain ⟨X,Y,hX,hY,hn,rfl⟩ := (seriesJoin_base L R none hLR (liftCapFactor_notColoop F S hnS) (liftCapFactor_notColoop Fᶜ T hnT) K).mp hK
    obtain ⟨x,hx,rfl⟩ := (map_isBase_iff _ _ _).mp hX
    obtain ⟨y,hy,rfl⟩ := (map_isBase_iff _ _ _).mp hY
    have H : ¬(none∈x ∧ none∈y) := by simpa only [none_mem_optionSubtypeMap_image] using hn
    exact ⟨x,y,hx,hy,H,(both x y hx hy H).2⟩

#print axioms eligibleCapVertices_eq_series_vertices
end KiwiLean.Speyer.Structure.Penultimate
