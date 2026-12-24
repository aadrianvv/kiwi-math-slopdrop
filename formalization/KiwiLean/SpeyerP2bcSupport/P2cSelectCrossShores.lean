module

public import KiwiLean.SpeyerP2bcSupport.P2cOverlappingFiveShores

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

theorem three_two_shores_force_cross_overlap {C : Set E} (hC : C.ncard=5)
    (A : Fin 3→Set E) (B : Fin 2→Set E) (hA : ∀ i,A i⊆C) (hB : ∀ j,B j⊆C)
    (a2 : ∀ i,(A i).ncard=2) (b2 : ∀ j,(B j).ncard=2)
    (aI : Function.Injective A) (bI : Function.Injective B)
    (noCross : ∀ i j,A i≠B j→Disjoint (A i) (B j)) : False := by
  have above : ∃ i j : Fin 3, i≠j ∧ ¬Disjoint (A i) (A j) := by
    by_contra! h
    have d01 := h 0 1 (by decide)
    have d02 := h 0 2 (by decide)
    have d12 := h 1 2 (by decide)
    have h01 : (A 0∪A 1).ncard=4 := by rw [ncard_union_eq d01,a2,a2]
    have dd : Disjoint (A 0∪A 1) (A 2) := disjoint_union_left.mpr ⟨d02,d12⟩
    have h012 : ((A 0∪A 1)∪A 2).ncard=6 := by rw [ncard_union_eq dd,h01,a2]
    have H := ncard_le_ncard (union_subset (union_subset (hA 0) (hA 1)) (hA 2))
    omega
  obtain ⟨i,j,hij,hd⟩ := above
  have hAi : A i≠A j := fun eq=> hij (aI eq)
  have noEq (k : Fin 2) : A i≠B k ∧ A j≠B k := by
    refine ⟨?_,?_⟩
    · intro e
      exact hd ((e.symm ▸ noCross j k (fun f=> hAi (e.trans f.symm))) : Disjoint (A j) (A i)).symm
    · intro e
      exact hd ((e.symm ▸ noCross i k (fun f=> hAi (f.trans e.symm))) : Disjoint (A i) (A j))
  have sub (k : Fin 2) : B k⊆C\(A i∪A j) := by
    intro x hx
    refine ⟨hB k hx,?_⟩
    rintro (hi|hj)
    · exact disjoint_left.mp (noCross i k (noEq k).1) hi hx
    · exact disjoint_left.mp (noCross j k (noEq k).2) hj hx
  have grow : 3≤(A i∪A j).ncard := by
    have H : A i⊂A i∪A j := by
      refine subset_union_left.ssubset_of_ne ?_
      intro eq
      have AJ : A j⊆A i := eq.symm ▸ subset_union_right
      exact hAi (preserved_two_set_if_subset AJ (a2 j) (a2 i)).symm
    have K := Set.ncard_lt_ncard H
    rw [a2] at K
    omega
  have c2 : (C\(A i∪A j)).ncard≤2 := by
    have K := ncard_sdiff_add_ncard_of_subset (union_subset (hA i) (hA j))
    omega
  have eq (k : Fin 2) : B k=C\(A i∪A j) := Set.eq_of_subset_of_ncard_le (sub k) (by rw [b2]; exact c2)
  exact (by decide : (0:Fin 2)≠1) (bI ((eq 0).trans (eq 1).symm))

#print axioms three_two_shores_force_cross_overlap
end KiwiLean.Speyer.Structure.Cells
