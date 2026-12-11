module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualG

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

theorem rankSplit_eq_disjointSum {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) :
    M = (M ↾ A).disjointSum (M ↾ B) (by simpa using h.2.2.1) := by
  let s := h.2.2.2.1
  have H (X : Set E) : X ⊆ M.E → X=(X∩A)∪(X∩B) := fun hX => by
    rw [←inter_union_distrib_left,s,inter_eq_self_of_subset_left hX]
  apply Matroid.ext_indep
  · simp [←s]
  · intro I hI
    rw [disjointSum_indep_iff,restrict_ground_eq,restrict_ground_eq,s,
      restrict_indep_iff,restrict_indep_iff]
    constructor
    · intro hi
      exact ⟨⟨hi.subset inter_subset_left,inter_subset_right⟩,
        ⟨hi.subset inter_subset_left,inter_subset_right⟩,hI⟩
    · rintro ⟨⟨ha,_⟩,⟨hb,_⟩,_⟩
      by_contra hn
      have hd : M.Dep I := ⟨hn,hI⟩
      obtain ⟨C,hCI,hC⟩ := hd.exists_isCircuit_subset
      rcases rankSplit_no_crossing_circuit h hC with hCA | hCB
      · exact hC.dep.not_indep (ha.subset (subset_inter hCI hCA))
      · exact hC.dep.not_indep (hb.subset (subset_inter hCI hCB))

theorem rankSplit_left_clean {M : Matroid E} {A B : Set E}
    (h : RankSplit (zRank M) M.E A B) (hc : cleanGround M) :
    cleanGround (M ↾ A) := by
  have hAG : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
  intro i hi
  rw [restrict_ground_eq] at hi
  refine ⟨?_,?_⟩
  · exact indep_singleton.mp (restrict_indep_iff.mpr
      ⟨(hc i (hAG hi)).1.indep,singleton_subset_iff.mpr hi⟩)
  · intro H
    obtain ⟨C,hC,hiC⟩ : ∃ C,M.IsCircuit C ∧ i∈C := by
      have := (hc i (hAG hi)).2
      rw [isColoop_iff_forall_notMem_isCircuit (hAG hi)] at this
      push Not at this
      exact this
    rcases rankSplit_no_crossing_circuit h hC with hCA | hCB
    · exact H.notMem_isCircuit ((restrict_isCircuit_iff hAG).mpr ⟨hC,hCA⟩) hiC
    · exact Set.disjoint_left.mp h.2.2.1 hi (hCB hiC)

theorem cleanGround_size_two {M : Matroid E} (hc : cleanGround M) (hG : M.E.Nonempty) :
    2≤M.E.ncard := by
  obtain ⟨i,hi⟩ := hG
  obtain ⟨C,hC,hiC⟩ : ∃ C, M.IsCircuit C ∧ i∈C := by
    have H := (hc i hi).2
    rw [isColoop_iff_forall_notMem_isCircuit hi] at H
    push Not at H
    exact H
  have hn : C.ncard ≠ 1 := fun H => by
    obtain ⟨j,rfl⟩ := ncard_eq_one.mp H
    have jEq : j=i := (mem_singleton_iff.mp hiC).symm
    subst j
    exact hC.dep.not_indep (hc i hi).1.indep
  have H : 0<C.ncard := (ncard_pos (Set.toFinite _)).mpr ⟨i,hiC⟩
  have H' := ncard_le_ncard hC.subset_ground
  omega

#print axioms rankSplit_eq_disjointSum
#print axioms cleanGround_size_two
end KiwiLean.Speyer.Structure
