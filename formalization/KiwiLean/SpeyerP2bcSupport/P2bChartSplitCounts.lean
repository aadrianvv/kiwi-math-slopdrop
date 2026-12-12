module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignJoin
public import KiwiLean.SpeyerP2aFullSupport.SpeyerRankCuts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical

variable {E : Type*} [Finite E] [DecidableEq E]

omit [DecidableEq E] in
theorem rankSplit_indep_union {D : Matroid E} {A B X Y : Set E}
    (h : RankSplit (zRank D) D.E A B) (hX : X⊆A) (hY : Y⊆B) :
    D.Indep (X∪Y) ↔ D.Indep X ∧ D.Indep Y := by
  constructor
  · intro H
    exact ⟨H.subset subset_union_left,H.subset subset_union_right⟩
  · rintro ⟨hI,hJ⟩
    apply independent_of_zRank_eq_zCard
    rw [rank_split_additive (by simp [zRank]) (zRank_submod D) h.2.2.1
      (h.2.2.2.2.trans (congrArg (zRank D) h.2.2.2.1).symm) hX hY,
      zRank_eq_zCard_of_basis hI.isBasis_self,zRank_eq_zCard_of_basis hJ.isBasis_self,
      zCard_union (h.2.2.1.mono hX hY)]

theorem rankSplit_independent_count {D : Matroid E} {A B : Set E}
    (h : RankSplit (zRank D) D.E A B) (S T : Finset E)
    (hS : (S : Set E)⊆A) (hT : (T : Set E)⊆B) :
    let P (X : Finset E) := D.Indep (X : Set E)
    (permitted (S∪T) P).card=(permitted S P).card*(permitted T P).card := by
  intro P
  have hd : Disjoint S T := Finset.disjoint_left.mpr
    (fun x hx hy=>Set.disjoint_left.mp h.2.2.1 (hS hx) (hT hy))
  have K : permitted (S∪T) P =
      ((permitted S P).product (permitted T P)).image (fun xy=>xy.1 ∪ xy.2) := by
    ext X
    constructor
    · intro H
      obtain ⟨hs,hi⟩ := (mem_permitted _ _ _).mp H
      refine Finset.mem_image.mpr ⟨(X∩S,X∩T),Finset.mem_product.mpr ⟨?_,?_⟩,
        (union_split S T X hs).symm⟩
      · exact (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hi.subset (by simp)⟩
      · exact (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hi.subset (by simp)⟩
    · rintro H
      obtain ⟨⟨Y,Z⟩,hp,rfl⟩ := Finset.mem_image.mp H
      obtain ⟨hY,hZ⟩ := Finset.mem_product.mp hp
      obtain ⟨hs,hI⟩ := (mem_permitted _ _ _).mp hY
      obtain ⟨ht,hJ⟩ := (mem_permitted _ _ _).mp hZ
      refine (mem_permitted _ _ _).mpr ⟨Finset.union_subset_union hs ht,?_⟩
      simpa only [P,Finset.coe_union] using (rankSplit_indep_union h
        ((Finset.coe_subset.mpr hs).trans hS) ((Finset.coe_subset.mpr ht).trans hT)).mpr ⟨hI,hJ⟩
  rw [K,Finset.card_image_of_injOn (permitted_union_injective S T hd P P)]
  exact Finset.card_product _ _

#print axioms rankSplit_independent_count
end KiwiLean.Speyer.Structure.Cells
