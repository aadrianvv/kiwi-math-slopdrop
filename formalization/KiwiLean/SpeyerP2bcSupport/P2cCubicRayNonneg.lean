module

public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid Set
open scoped Classical

variable {E : Type*} [Finite E]

theorem cubic_ray_nonneg_of_spanning_circuit (D K : Matroid E) {C : Set E}
    (hC : D.IsCircuit C) (hK : K.Spanning C) (a : E) (ha : a∈C) :
    ∃ I, D.IsBase I ∧ (C\{a})⊆I ∧ a∉I ∧
      ∀ F, K.IsFlat F → F ≠ K.E →
        0 ≤ zRank D F - zCard (I∩F) - (if a∈F then 1 else 0) := by
  obtain ⟨I,hI,hCI⟩ := (hC.sdiff_singleton_indep ha).exists_isBase_superset
  have Hsub : C⊆insert a I := by
    intro x hx
    by_cases h : x=a
    · exact mem_insert_iff.mpr (Or.inl h)
    · exact mem_insert_iff.mpr (Or.inr (hCI ⟨hx,h⟩))
  have haI : a∉I := by
    intro h
    exact hC.not_indep (hI.indep.subset (by simpa only [Set.insert_eq_of_mem h] using Hsub))
  refine ⟨I,hI,hCI,haI,?_⟩
  intro F hF hp
  by_cases haf : a∈F
  · have hin : D.Indep (insert a (I∩F)) := by
      by_contra hb
      have hDep := (not_indep_iff (insert_subset (hC.subset_ground ha) (inter_subset_left.trans hI.subset_ground))).mp hb
      obtain ⟨B,hB,hBC⟩ := hDep.exists_isCircuit_subset
      have hbB : B⊆insert a I := hB.trans (insert_subset (mem_insert a I) (inter_subset_left.trans (subset_insert a I)))
      have e : B=C := (hBC.eq_fundCircuit_of_subset hI.indep hbB).trans
        (hC.eq_fundCircuit_of_subset hI.indep Hsub).symm
      have hCF : C⊆F := e ▸ hB.trans (insert_subset haf inter_subset_right)
      exact hp (hF.closure.symm.trans (hK.closure_eq_of_superset hCF))
    have hj : insert a (I∩F) ⊆ F := insert_subset haf inter_subset_right
    have H := zRank_mono D hj
    rw [zRank_eq_zCard_of_basis hin.isBasis_self] at H
    have K : zCard (insert a (I∩F)) = zCard (I∩F)+1 := by
      have hEq := ncard_insert_of_notMem (show a∉I∩F from fun h=>haI h.1)
      change ((insert a (I∩F)).ncard:ℤ)=((I∩F).ncard:ℤ)+1
      exact_mod_cast hEq
    rw [K] at H
    simp only [ite_eq_left haf]
    omega
  · have hJ : D.Indep (I∩F) := hI.indep.subset inter_subset_left
    have H := zRank_mono D (inter_subset_right : I∩F⊆F)
    rw [zRank_eq_zCard_of_basis hJ.isBasis_self] at H
    simp only [ite_eq_right haf,sub_zero]
    omega

#print axioms cubic_ray_nonneg_of_spanning_circuit
end KiwiLean.Speyer.Structure.Cells
