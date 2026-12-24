module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverFaceSplit
public import KiwiLean.SpeyerP2bcSupport.P2bReserveFreeChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical BigOperators

variable {E : Type}

def markSubtypeMap (F : Set E) : Option F→Option E := Option.map Subtype.val

theorem markSubtypeMap_injective (F : Set E) : Function.Injective (markSubtypeMap F) := by
  intro i j h
  cases i <;> cases j <;> simp_all [markSubtypeMap,Subtype.ext_iff]

theorem markSubtypeMap_range (F : Set E) : range (markSubtypeMap F)=markedOldSet F := by
  ext i
  cases i with
  | none => exact ⟨fun _=>mem_insert _ _,fun _=>⟨none,rfl⟩⟩
  | some i =>
    constructor
    · rintro ⟨j,hj⟩
      cases j with
      | none => simp [markSubtypeMap] at hj
      | some j =>
        have h : j.val=i := Option.some.inj hj
        exact mem_insert_of_mem _ ⟨j.val,j.property,congrArg some h⟩
    · intro hi
      obtain ⟨j,hj,h⟩ := (mem_insert_iff.mp hi).resolve_left (by simp)
      exact ⟨some ⟨j,hj⟩,h⟩

theorem markSubtypeMap_preimages (F : Set E) (Y : Set (Option F)) :
    Option.some ⁻¹' (markSubtypeMap F '' Y) = Subtype.val '' (Option.some ⁻¹' Y) ∧
      (none ∈ markSubtypeMap F '' Y ↔ none ∈ Y) := by
  constructor
  · ext i
    constructor
    · rintro ⟨j,hj,h⟩
      cases j with
      | none => simp [markSubtypeMap] at h
      | some j => exact ⟨j,hj,Option.some.inj h⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨some j,hj,rfl⟩
  · constructor
    · rintro ⟨j,hj,h⟩
      cases j with
      | none => exact hj
      | some j => simp [markSubtypeMap] at h
    · exact fun h=>⟨none,h,rfl⟩

variable [Fintype E]

theorem marked_restriction_eq_comap (N : Matroid E) (C : Set E→Prop)
    (cut : ModularCutAxioms (zRank N) C) (F : Set E) :
    (capMarkMatroid N C cut).comap (markSubtypeMap F) =
      capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
        (cutOnSubtype_modular N C cut F) := by
  apply Matroid.ext_indep
  · rw [comap_ground_eq,capMarkMatroid_ground,capMarkMatroid_ground,preimage_univ]
  · intro Y _
    have H : zRank ((capMarkMatroid N C cut).comap (markSubtypeMap F)) Y =
        zRank (capMarkMatroid (N.comap (Subtype.val : F→E)) (fun X=>C (Subtype.val '' X))
          (cutOnSubtype_modular N C cut F)) Y := by
      have L : zRank ((capMarkMatroid N C cut).comap (markSubtypeMap F)) Y =
          zRank (capMarkMatroid N C cut) (markSubtypeMap F '' Y) := by simp [zRank]
      rw [L,capMarkMatroid_rank,capMarkMatroid_rank,markedRank,markedRank,
        (markSubtypeMap_preimages F Y).1,(markSubtypeMap_preimages F Y).2]
      simp only [zRank,eRk_comap]
    have K (M : Matroid (Option F)) : M.Indep Y ↔ zRank M Y=zCard Y := by
      rw [indep_iff_eRk_eq_encard_of_finite (Set.toFinite Y)]
      unfold zRank zCard
      rw [Int.ofNat_inj]
      constructor
      · exact congrArg ENat.toNat
      · intro h
        rw [←ENat.natCast_toNat (finite_eRk M Y),←ENat.natCast_toNat (finite_encard Y),h]
    rw [K,K,H]

#print axioms marked_restriction_eq_comap
end KiwiLean.Speyer.Structure.Penultimate
