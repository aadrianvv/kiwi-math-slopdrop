module

public import KiwiLean.SpeyerP2bcSupport.P2bActivityCircuits

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators
private theorem zRank_empty {E : Type*} (M : Matroid E) [Finite E] : zRank M ∅=0 := by simp [zRank]

variable {E : Type*} [Finite E]

theorem zRank_finset_iUnion_le {J : Type*} (M : Matroid E) (P : J→Set E) (s : Finset J) :
    zRank M (⋃ j∈s,P j)≤∑ j∈s,zRank M (P j) := by
  induction s using Finset.induction_on with
  | empty => simp [zRank]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.set_biUnion_insert]
    have H := zRank_submod M (P j) (⋃ i∈s,P i)
    have h0 := zRank_mono M (empty_subset (P j∩⋃ i∈s,P i))
    rw [zRank_empty] at h0
    omega

theorem diagonal_rank_le_part (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (Y : Set E) (hy : Y⊆M.E) (hn : Y.Nonempty) :
    zRank (diagonalDilworth M hNL) Y≤2*zRank M Y-1 := by
  obtain ⟨I,hI⟩ := (diagonalDilworth M hNL).exists_isBasis Y hy
  rw [zRank_eq_zCard_of_basis hI]
  by_cases h : I.Nonempty
  · have H := ((diagonalDilworth_indep M hNL I).mp hI.indep).2 I Subset.rfl h
    have H' := zRank_mono M hI.subset
    omega
  · obtain ⟨e,he⟩ := hn
    have H := zRank_mono M (singleton_subset_iff.mpr he)
    have he' : zRank M ({e}:Set E)=1 := by simp [zRank,(hNL e (hy he)).eRk_eq]
    rw [he'] at H
    rw [not_nonempty_iff_eq_empty.mp h,zCard_ncard,ncard_empty]
    omega

theorem diagonal_not_connected_of_rank_deficiency (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    (hM : M.E.Nonempty)
    (h : zRank (diagonalDilworth M hNL) M.E < 2*zRank M M.E-1) :
    ¬RankIsConnected (diagonalDilworth M hNL) := by
  let D := diagonalDilworth M hNL
  obtain ⟨J,instJ,P,hP,hpair,hU,hr⟩ := diagonalDilworth_rank_partition M hNL
  let : Fintype J := instJ
  have eg : D.E=M.E := rfl
  change zRank D M.E < 2*zRank M M.E-1 at h
  change zRank D M.E = ∑ j,(2*zRank M (P j)-1) at hr
  have hsub (j : J) : P j⊆M.E := fun _ hx=>hU ▸ mem_iUnion.mpr ⟨j,hx⟩
  have hlt : ∃ (i j : J), i≠j := by
    obtain ⟨e,he⟩ := hM
    have hEU : e∈⋃ j,P j := hU.symm ▸ he
    obtain ⟨i,_⟩ := mem_iUnion.mp hEU
    by_contra! hEq
    have hh : P i=M.E := by
      rw [←hU]
      apply subset_antisymm
      · intro x hx; exact mem_iUnion.mpr ⟨i,hx⟩
      · intro x hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact hEq j i ▸ hj
    have S : (Finset.univ : Finset J)={i} := by ext j; simp [hEq j i]
    rw [S,Finset.sum_singleton,hh] at hr
    omega
  obtain ⟨i,j,hij⟩ := hlt
  let F : Finset J := Finset.univ.erase i
  let A := P i
  let B := ⋃ k∈F,P k
  have hB : B.Nonempty := by
    obtain ⟨x,hx⟩ := hP j
    refine ⟨x,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨?_,hx⟩⟩⟩
    simp [F,hij.symm]
  have hAB : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hx hxb
    obtain ⟨k,hk⟩ := mem_iUnion.mp hxb
    obtain ⟨hkF,hkx⟩ := mem_iUnion.mp hk
    have hn : k≠i := (Finset.mem_erase.mp hkF).1
    exact disjoint_left.mp (hpair hn.symm) hx hkx
  have hG : A∪B=M.E := by
    rw [←hU]
    ext x; constructor
    · rintro (ha|hb)
      · exact mem_iUnion.mpr ⟨i,ha⟩
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hb
        obtain ⟨_,hkP⟩ := mem_iUnion.mp hk
        exact mem_iUnion.mpr ⟨k,hkP⟩
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      by_cases q : k=i
      · subst k
        exact Or.inl hk
      · exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨by simp [F,q],hk⟩⟩)
  have hAub := diagonal_rank_le_part M hNL A (hsub i) (hP i)
  have hBub : zRank D B≤∑ k∈F,(2*zRank M (P k)-1) :=
    (zRank_finset_iUnion_le D P F).trans (Finset.sum_le_sum (fun k _=>diagonal_rank_le_part M hNL _ (hsub k) (hP k)))
  change zRank D A≤2*zRank M (P i)-1 at hAub
  have hu := Finset.sum_erase_add (s:=(Finset.univ : Finset J)) (fun k=>2*zRank M (P k)-1) (Finset.mem_univ i)
  have hR : zRank D A+zRank D B≤zRank D D.E := by
    rw [eg,hr,←hu]
    change zRank D B≤∑ k∈Finset.univ.erase i,(2*zRank M (P k)-1) at hBub
    omega
  have hL := zRank_submod D A B
  rw [Set.disjoint_iff_inter_eq_empty.mp hAB,zRank_empty,zero_add,hG,←eg] at hL
  exact fun H=>H A B ⟨hP i,hB,hAB,hG.trans eg.symm,le_antisymm hR hL⟩

#print axioms diagonal_not_connected_of_rank_deficiency
end KiwiLean.Speyer.Structure.Penultimate
