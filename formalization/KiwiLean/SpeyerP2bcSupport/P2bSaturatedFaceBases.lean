module

public import KiwiLean.SpeyerP2bcSupport.P2bActiveBasisRankSplit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Matroid
open scoped Classical

variable {E : Type*}

theorem saturated_base_iff_product (S : Matroid E) {X U : Set E} (hX : X⊆S.E) :
    (S.IsBase U ∧ S.IsBasis (U∩X) X) ↔
      (S ↾ X).IsBase (U∩X) ∧ (S ／ X).IsBase (U\X) ∧ U⊆S.E := by
  constructor
  · rintro ⟨hb,hi⟩
    refine ⟨hi.restrict_isBase,?_,hb.subset_ground⟩
    have H := hi.contract_sdiff_isBasis_sdiff hb.isBasis_ground inter_subset_left
    have K : U\(U∩X)=U\X := by ext x; simp only [mem_sdiff,mem_inter_iff];tauto
    rw [K] at H
    rw [hi.contract_eq_contract_delete,delete_eq_restrict]
    rw [isBase_restrict_iff (sdiff_subset : (S ／ (U∩X)).E\(X\(U∩X))⊆(S ／ (U∩X)).E)]
    have Eq : (S ／ (U∩X)).E\(X\(U∩X))=S.E\X := by
      rw [contract_ground]
      ext x
      simp only [mem_sdiff,mem_inter_iff]
      tauto
    rwa [Eq]
  · rintro ⟨hi,hj,hUE⟩
    have hI : S.IsBasis (U∩X) X := (isBase_restrict_iff hX).mp hi
    have hJ := hj
    rw [hI.contract_eq_contract_delete,delete_eq_restrict,
      isBase_restrict_iff (sdiff_subset : (S ／ (U∩X)).E\(X\(U∩X))⊆(S ／ (U∩X)).E)] at hJ
    have E : (S ／ (U∩X)).E\(X\(U∩X)) = S.E\X := by
      rw [contract_ground]
      ext x
      simp only [mem_sdiff,mem_inter_iff]
      tauto
    rw [E] at hJ
    have Q := hI.indep.union_isBasis_union_of_contract_isBasis hJ
    have Ue : (U\X)∪(U∩X)=U := by rw [union_comm,inter_union_sdiff]
    have G : (S.E\X)∪(U∩X) = S.E\(X\U) := by
      ext x
      have hh := @hUE x
      simp only [mem_union,mem_inter_iff,mem_sdiff]
      tauto
    rw [Ue,G] at Q
    have hSX : S.closure (S.E\(X\U))=S.E := by
      apply Subset.antisymm (S.closure_subset_ground _)
      intro x hx
      by_cases h : x∈X
      · have hs : U∩X⊆S.E\(X\U) := by
          intro y hy
          exact ⟨hUE hy.1,fun hy' => hy'.2 hy.1⟩
        exact S.closure_subset_closure hs (hI.subset_closure h)
      · exact S.subset_closure _ sdiff_subset ⟨hx,fun v=>h v.1⟩
    exact ⟨isBase_iff_indep_closure_eq.mpr ⟨Q.indep,Q.closure_eq_closure.trans hSX⟩,hI⟩

/-- On the face saturating G, a second saturation containing G constrains
only the exterior contraction basis. -/
theorem saturated_base_nested_iff_exterior [Finite E] (S : Matroid E) {G X U : Set E}
    (hGX : G⊆X) (hXE : X⊆S.E) (hU : S.IsBase U)
    (hG : S.IsBasis (U∩G) G) :
    S.IsBasis (U∩X) X ↔ (S ／ G).IsBasis ((U\G)∩(X\G)) (X\G) := by
  let A := U∩G
  let B := (U\G)∩(X\G)
  have gr : zRank S G=zCard A := zRank_eq_zCard_of_basis hG
  have E : A∪B=U∩X := by
    ext x; have g := @hGX x
    simp only [A,B,mem_union,mem_inter_iff,mem_sdiff]
    tauto
  have dis : Disjoint A B := by
    exact (disjoint_sdiff_right : Disjoint G (X\G)).mono inter_subset_right inter_subset_right
  have Eq := zCard_union dis
  rw [E,←gr] at Eq
  have hGg := hGX.trans hXE
  have C : X\G⊆(S ／ G).E := by rw [contract_ground]; exact sdiff_subset_sdiff_left hXE
  have Q := zRank_contract_add S hGg (show X\G⊆S.E\G from C)
  rw [sdiff_union_of_subset hGX] at Q
  have HB : (S ／ G).IsBase (U\G) := ((saturated_base_iff_product S hGg).mp ⟨hU,hG⟩).2.1
  constructor
  · intro hx
    apply basis_of_indep_card_eq (HB.indep.inter_right _) inter_subset_right C
    have H := zRank_eq_zCard_of_basis hx
    change zCard B=zRank (S ／ G) (X\G)
    omega
  · intro hx
    apply basis_of_indep_card_eq (hU.indep.inter_right _) inter_subset_right hXE
    have H := zRank_eq_zCard_of_basis hx
    change zRank (S ／ G) (X\G)=zCard B at H
    omega


#print axioms saturated_base_iff_product
#print axioms saturated_base_nested_iff_exterior
end KiwiLean.Speyer.Structure.Penultimate
