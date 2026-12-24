module

public import KiwiLean.SpeyerP2bcSupport.P2bDilworthRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set Finset
open scoped Classical BigOperators

universe u
variable {E : Type u} [Finite E]

theorem diagonalDilworth_rank_partition (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e) :
    ∃ (J : Type u) (_ : Fintype J) (P : J→Set E),
      (∀ j,(P j).Nonempty) ∧ Pairwise (fun i j=>Disjoint (P i) (P j)) ∧
        (⋃ j,P j)=M.E ∧ zRank (diagonalDilworth M hNL) M.E=∑ j,(2*zRank M (P j)-1) := by
  classical
  obtain ⟨I,hI⟩ := (diagonalDilworth M hNL).exists_isBase
  let Q := maxDiagonalBlocks M I
  let P (j : Q) : Set E := Subtype.val '' (diagonalBlockLabel M hNL hI ⁻¹' {j})
  refine ⟨↥Q, inferInstance,P,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨e,he⟩ := (mem_maxDiagonalBlocks.mp j.property).1.2.1
    have hh := ((mem_maxDiagonalBlocks.mp j.property).1.1.trans
      ((diagonalDilworth_indep M hNL I).mp hI.indep).1) he
    exact ⟨e,⟨⟨e,hh⟩,Subtype.ext (diagonalBlockLabel_contains_iff M hNL hI ⟨e,hh⟩ j.property he),rfl⟩⟩
  · intro i j hne
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨x,hx,rfl⟩ ⟨y,hy,hy'⟩
    have he : y=x := Subtype.ext hy'
    subst y
    have hi : diagonalBlockLabel M hNL hI x=i := hx
    have hj : diagonalBlockLabel M hNL hI x=j := hy
    exact hne (hi.symm.trans hj)
  · apply le_antisymm
    · intro e he
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
      obtain ⟨x,_,rfl⟩ := hj
      exact x.property
    · intro e he
      let x : M.E := ⟨e,he⟩
      exact Set.mem_iUnion.mpr ⟨diagonalBlockLabel M hNL hI x,⟨x,rfl,rfl⟩⟩
  · have hG : (diagonalDilworth M hNL).E=M.E := rfl
    have rI : zRank (diagonalDilworth M hNL) M.E=zCard I :=
      hG ▸ zRank_eq_zCard_of_basis hI.isBasis_ground
    rw [rI,←maxDiagonalBlocks_rank_sum M hNL ((diagonalDilworth_indep M hNL I).mp hI.indep)]
    have E (j : Q) : zRank M (P j)=zRank M j.val := diagonalBlockLabel_fiber_rank M hNL hI j
    simp_rw [E]
    exact (Finset.sum_attach Q (fun B=>2*zRank M B-1)).symm

theorem diagonalDilworth_rank_le_partition (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {J : Type*} [Fintype J] (P : J→Set E)
    (hN : ∀ j,(P j).Nonempty) (hU : (⋃ j,P j)=M.E) :
    zRank (diagonalDilworth M hNL) M.E≤∑ j,(2*zRank M (P j)-1) := by
  classical
  obtain ⟨I,hI⟩ := (diagonalDilworth M hNL).exists_isBase
  have hi := (diagonalDilworth_indep M hNL I).mp hI.indep
  have rI : zRank (diagonalDilworth M hNL) M.E=zCard I := zRank_eq_zCard_of_basis hI.isBasis_ground
  let κ (X : Set E) : Finset E := (Set.toFinite X).toFinset
  have K (X : Set E) (x : E) : x∈κ X ↔ x∈X := Set.Finite.mem_toFinset _
  have Kcard (X : Set E) : (κ X).card=X.ncard := (Set.ncard_eq_toFinset_card X _).symm
  have hCover : κ I⊆Finset.univ.biUnion (fun j=>κ (I∩P j)) := by
    intro x hx
    have H : x∈⋃ j,P j := hU.symm ▸ hi.1 ((K I x).mp hx)
    obtain ⟨j,hj⟩ := mem_iUnion.mp H
    exact Finset.mem_biUnion.mpr ⟨j,mem_univ _,(K _ x).mpr ⟨(K _ x).mp hx,hj⟩⟩
  have H := (Finset.card_le_card hCover).trans Finset.card_biUnion_le
  rw [rI]
  calc
    _ ≤ ∑ j,((κ (I∩P j)).card:ℤ) := by
      change ((I.ncard:ℕ):ℤ)≤_
      rw [←Kcard,←Nat.cast_sum]
      exact_mod_cast H
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Kcard]
      by_cases hj : (I∩P j).Nonempty
      · have E := hi.2 (I∩P j) inter_subset_left hj
        have hle := zRank_mono M (inter_subset_right : I∩P j⊆P j)
        change ((I∩P j).ncard:ℤ)+1≤_ at E
        omega
      · have HE := not_nonempty_iff_eq_empty.mp hj
        obtain ⟨x,hx⟩ := hN j
        have hM : x∈M.E := hU ▸ mem_iUnion.mpr ⟨j,hx⟩
        have Hr : zRank M ({x}:Set E)=1 := by simp [zRank,(hNL x hM).eRk_eq]
        have HH := zRank_mono M (singleton_subset_iff.mpr hx)
        rw [HE,Set.ncard_empty,Int.natCast_zero]
        omega

#print axioms diagonalDilworth_rank_partition
#print axioms diagonalDilworth_rank_le_partition
end KiwiLean.Speyer.Structure.Penultimate
