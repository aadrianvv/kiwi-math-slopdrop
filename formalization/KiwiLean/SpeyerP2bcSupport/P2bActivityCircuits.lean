module

public import KiwiLean.SpeyerP2bcSupport.P2bDilworthPartition
public import KiwiLean.SpeyerP2bcSupport.BasePacking

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem diagonal_circuit_count (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {C : Set E} (hC : (diagonalDilworth M hNL).IsCircuit C) :
    zCard C=2*zRank M C := by
  let D := diagonalDilworth M hNL
  have g : D.E=M.E := rfl
  have hCE : C⊆M.E := g ▸ hC.subset_ground
  have hn : C.Nonempty := hC.nonempty
  have prop {A : Set E} (hA : A⊂C) : diagonalDilworthIndep M A :=
    (diagonalDilworth_indep M hNL A).mp (hC.ssubset_indep hA)
  have hlo : 2*zRank M C≤zCard C := by
    by_contra! h
    apply hC.dep.not_indep
    apply (diagonalDilworth_indep M hNL C).mpr
    refine ⟨hCE,fun A hA hN => ?_⟩
    by_cases q : A=C
    · subst A; omega
    · exact (prop (hA.ssubset_of_ne q)).2 _ Subset.rfl hN
  obtain ⟨e,he⟩ := hn
  let A := C\{e}
  have ha : A⊂C := by
    refine sdiff_subset.ssubset_of_ne (fun h => ?_)
    have H : e∈C\{e} := h.symm ▸ he
    exact H.2 rfl
  have hc : zCard A+1=zCard C := by
    simp only [zCard_ncard]
    have K := ncard_sdiff_singleton_add_one he
    change A.ncard+1=C.ncard at K
    omega
  have hA : A.Nonempty := by
    by_contra hZ
    have HZ := not_nonempty_iff_eq_empty.mp hZ
    have H : zRank M ({e}:Set E)=1 := by simp [zRank,(hNL e (hCE he)).eRk_eq]
    have hm := zRank_mono M (singleton_subset_iff.mpr he)
    rw [HZ,zCard_ncard,ncard_empty] at hc
    omega
  have HH := (prop ha).2 _ Subset.rfl hA
  have Hr := zRank_mono M ha.subset
  omega

theorem diagonal_circuit_splits_into_bases (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {C : Set E} (hC : (diagonalDilworth M hNL).IsCircuit C) :
    ∃ A B, M.IsBasis A C ∧ M.IsBasis B C ∧ Disjoint A B ∧ A∪B=C := by
  have hCE : C⊆M.E := hC.subset_ground
  have hc := diagonal_circuit_count M hNL hC
  have H := twoPartition_of_rank_condition (M ↾ C) (M ↾ C) C rfl rfl (by
    intro X hX
    simp only [zRank,M.restrict_eRk_eq hX]
    change zCard X≤zRank M X+zRank M X
    by_cases h : X=C
    · subst X; omega
    by_cases hx : X.Nonempty
    · have hI := (diagonalDilworth_indep M hNL X).mp (hC.ssubset_indep (hX.ssubset_of_ne h))
      have hh := hI.2 X Subset.rfl hx
      omega
    · rw [not_nonempty_iff_eq_empty.mp hx]
      simp [zCard,zRank])
  obtain ⟨A,B,hA,hB,hd,hAB⟩ := H
  have a := (restrict_indep_iff.mp hA)
  have b := (restrict_indep_iff.mp hB)
  have rA := indep_card_le_rank a.1 a.2
  have rB := indep_card_le_rank b.1 b.2
  have rU := zCard_union hd
  rw [hAB] at rU
  exact ⟨A,B,basis_of_indep_card_eq a.1 a.2 hCE (by omega),
    basis_of_indep_card_eq b.1 b.2 hCE (by omega),hd,hAB⟩

#print axioms diagonal_circuit_splits_into_bases
end KiwiLean.Speyer.Structure.Penultimate
