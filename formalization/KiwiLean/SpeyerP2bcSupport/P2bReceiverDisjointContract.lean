module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverForwardInterior

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

theorem disjointSum_rank_on_union (L R : Matroid E) (hd : Disjoint L.E R.E)
    {A B : Set E} (hA : A⊆L.E) (hB : B⊆R.E) :
    zRank (L.disjointSum R hd) (A∪B)=zRank L A+zRank R B := by
  let Q := L.disjointSum R hd
  obtain ⟨I,hI⟩ := L.exists_isBasis A hA
  obtain ⟨J,hJ⟩ := R.exists_isBasis B hB
  have IA : (I∪J)∩L.E=I := by
    ext x; have K := (Set.disjoint_left.mp hd) (a:=x)
    have h₁ : x∈I→x∈L.E := fun h=>hI.subset.trans hA h
    have h₂ : x∈J→x∈R.E := fun h=>hJ.subset.trans hB h
    simp only [mem_union,mem_inter_iff]; tauto
  have JB : (I∪J)∩R.E=J := by
    ext x; have K := (Set.disjoint_left.mp hd) (a:=x)
    have h₁ : x∈I→x∈L.E := fun h=>hI.subset.trans hA h
    have h₂ : x∈J→x∈R.E := fun h=>hJ.subset.trans hB h
    simp only [mem_union,mem_inter_iff]; tauto
  have hGround : A∪B⊆Q.E := by
    rw [disjointSum_ground_eq]; exact union_subset_union hA hB
  have Ij : Q.Indep (I∪J) := by
    rw [disjointSum_indep_iff,IA,JB]
    exact ⟨hI.indep,hJ.indep,(union_subset_union hI.subset hJ.subset).trans (union_subset_union hA hB)⟩
  have B' : Q.IsBasis (I∪J) (A∪B) := by
    apply Ij.isBasis_of_forall_insert (union_subset_union hI.subset hJ.subset)
    intro e he
    have eGround : insert e (I∪J) ⊆ Q.E := (insert_subset he.1 (union_subset_union hI.subset hJ.subset)).trans hGround
    refine ⟨fun hind=>?_,eGround⟩
    rcases he.1 with h|h
    · have hL : insert e I⊆(insert e (I∪J))∩L.E :=
        subset_inter (insert_subset_insert subset_union_left) (insert_subset (hA h) hI.indep.subset_ground)
      exact (hI.insert_dep ⟨h,fun hi=>he.2 (Or.inl hi)⟩).not_indep ((disjointSum_indep_iff.mp hind).1.subset hL)
    · have hR : insert e J⊆(insert e (I∪J))∩R.E :=
        subset_inter (insert_subset_insert subset_union_right) (insert_subset (hB h) hJ.indep.subset_ground)
      exact (hJ.insert_dep ⟨h,fun hi=>he.2 (Or.inr hi)⟩).not_indep ((disjointSum_indep_iff.mp hind).2.1.subset hR)
  rw [zRank_eq_zCard_of_basis B',zRank_eq_zCard_of_basis hI,zRank_eq_zCard_of_basis hJ,
    zCard_union (hd.mono hI.indep.subset_ground hJ.indep.subset_ground)]

theorem disjointSum_contract_left_explicit (L R : Matroid E) (hd : Disjoint L.E R.E) :
    (L.disjointSum R hd) ／ L.E=R := by
  let Q := L.disjointSum R hd
  have ge : (Q ／ L.E).E=R.E := by
    change ((L.disjointSum R hd) ／ L.E).E=_
    rw [contract_ground,disjointSum_ground_eq]
    ext x
    have H := (Set.disjoint_left.mp hd) (a:=x)
    simp only [mem_sdiff,mem_union]; tauto
  apply matroid_eq_of_zRanks ge
  intro X hx
  have hX : X⊆R.E := ge ▸ hx
  have E' : X⊆Q.E\L.E := hx
  have H := zRank_contract_add Q (show L.E⊆Q.E from by rw [disjointSum_ground_eq]; exact subset_union_left) E'
  have K := disjointSum_rank_on_union L R hd (Subset.rfl : L.E⊆L.E) hX
  have lr : zRank Q L.E=zRank L L.E := by
    have H := congrArg (fun M : Matroid E=>zRank M L.E) (restrict_disjointSum_left_explicit L R hd)
    change zRank (Q ↾ L.E) L.E=zRank L L.E at H
    simpa only [zRank,Q.restrict_eRk_eq Subset.rfl] using H
  rw [lr,union_comm X L.E,K] at H
  change zRank (Q ／ L.E) X=_
  omega

#print axioms disjointSum_contract_left_explicit
end KiwiLean.Speyer.Structure.Penultimate
