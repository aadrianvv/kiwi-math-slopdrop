module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRankCuts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

def balancedSaturated (M : Matroid E) (X : Set E) : Prop :=
  X⊆M.E ∧ zCard X=2*zRank M X

theorem balancedSaturated_modular (M : Matroid E) (hn : ∀ X⊆M.E,zCard X≤2*zRank M X)
    {A B : Set E} (hA : balancedSaturated M A) (hB : balancedSaturated M B) :
    balancedSaturated M (A∪B) ∧ balancedSaturated M (A∩B) ∧
      zRank M (A∪B)+zRank M (A∩B)=zRank M A+zRank M B := by
  have E := ncard_union_add_ncard_inter A B
  have E' : zCard (A∪B)+zCard (A∩B)=zCard A+zCard B := by
    change (((A∪B).ncard:ℤ)+((A∩B).ncard:ℤ))=(A.ncard:ℤ)+(B.ncard:ℤ)
    exact_mod_cast E
  have hU := union_subset hA.1 hB.1
  have hI : A∩B⊆M.E := inter_subset_left.trans hA.1
  have U := hn (A∪B) hU
  have I := hn (A∩B) hI
  have H := zRank_submod M A B
  rw [hA.2,hB.2] at E'
  exact ⟨⟨hU,by omega⟩,⟨hI,by omega⟩,by omega⟩

theorem balancedSaturated_contract_iff (M : Matroid E) {F X : Set E}
    (hF : balancedSaturated M F) (hX : X⊆M.E) (hFX : F⊆X) :
    balancedSaturated M X ↔ balancedSaturated (M ／ F) (X\F) := by
  have hs : X\F⊆M.E\F := sdiff_subset_sdiff_left hX
  have H := zRank_contract_add M hF.1 hs
  rw [sdiff_union_of_subset hFX] at H
  have E := ncard_sdiff_add_ncard_of_subset hFX
  have E' : zCard (X\F)+zCard F=zCard X := by
    change (((X\F).ncard:ℤ)+(F.ncard:ℤ))=(X.ncard:ℤ)
    exact_mod_cast E
  unfold balancedSaturated
  rw [contract_ground]
  exact ⟨fun h=>⟨hs,by have := h.2; have := hF.2; omega⟩,
    fun h=>⟨hX,by have := h.2; have := hF.2; omega⟩⟩

theorem balancedSaturated_atomic_disjoint (M : Matroid E) (hn : ∀ X⊆M.E,zCard X≤2*zRank M X)
    {A B : Set E} (hA : balancedSaturated M A) (hB : balancedSaturated M B)
    (hminA : ∀ X ⊂ A, balancedSaturated M X → X=∅)
    (hminB : ∀ X ⊂ B, balancedSaturated M X → X=∅)
    (hne : A ≠ B) : Disjoint A B := by
  have H := (balancedSaturated_modular M hn hA hB).2.1
  apply disjoint_iff_inter_eq_empty.mpr
  by_cases e : A∩B=A
  · have h : A∩B ≠ B := fun eq => hne (e.symm.trans eq)
    exact hminB _ (inter_subset_right.ssubset_of_ne h) H
  · exact hminA _ (inter_subset_left.ssubset_of_ne e) H

#print axioms balancedSaturated_modular
#print axioms balancedSaturated_contract_iff
#print axioms balancedSaturated_atomic_disjoint
end KiwiLean.Speyer.Structure.Cells
