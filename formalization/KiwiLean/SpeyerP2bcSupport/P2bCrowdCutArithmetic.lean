module

public import KiwiLean.SpeyerP2bcSupport.P2bCrowdTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical

variable {E : Type*} [Finite E]

theorem crowding_strict_from_local_split (M : Matroid E) (hm : CircuitConnected M)
    (F X : Set E) (hF : F⊆M.E) (hX : X⊂M.E) (hne : X.Nonempty)
    (hFbound : ((X∩F).ncard:ℤ)-2*zRank M (X∩F) ≤
      (F.ncard:ℤ)+1-2*zRank M F)
    (hFstrict : (X∩F).Nonempty → ((X∩F).ncard:ℤ)-2*zRank M (X∩F) <
      (F.ncard:ℤ)+1-2*zRank M F)
    (hTbound : ((X\F).ncard:ℤ)-2*zRank (M ／ F) (X\F) ≤
      ((M.E\F).ncard:ℤ)-2*zRank (M ／ F) (M.E\F))
    (hTeq : ((X\F).ncard:ℤ)-2*zRank (M ／ F) (X\F) =
      ((M.E\F).ncard:ℤ)-2*zRank (M ／ F) (M.E\F) →
      zRank (M ／ F) (X\F) + zRank (M ／ F) ((M.E\F)\(X\F)) =
        zRank (M ／ F) (M.E\F)) :
    (X.ncard:ℤ)-2*zRank M X < (M.E.ncard:ℤ)+1-2*zRank M M.E := by
  have HX := ncard_inter_add_ncard_sdiff_eq_ncard X F
  have HE := ncard_sdiff_add_ncard_of_subset hF
  have H := zRank_submod M X F
  have U := zRank_contract_add M hF (show X\F⊆M.E\F from
    sdiff_subset_sdiff_left hX.subset)
  have UF : (X\F)∪F=X∪F := by ext i; simp only [mem_sdiff,mem_union]; tauto
  rw [UF] at U
  rw [←U] at H
  have R := zRank_contract_add M hF (show M.E\F⊆M.E\F from Subset.rfl)
  rw [sdiff_union_of_subset hF] at R
  by_contra! h
  have Z : ¬(X∩F).Nonempty := fun a => by have := hFstrict a; omega
  have hd : X∩F=∅ := not_nonempty_iff_eq_empty.mp Z
  have dis := disjoint_iff_inter_eq_empty.mpr hd
  have YC : ((M.E\F)\(X\F))∪F=M.E\X := by
    ext i
    have H₁ := @hF i
    have H₂ := (Set.disjoint_left.mp dis : ∀ ⦃a⦄, a ∈ X → a ∉ F) (a:=i)
    simp only [mem_sdiff,mem_union]
    tauto
  have eqT := hTeq (by omega)
  have HR : zRank M X=zRank (M ／ F) (X\F) := by
    have W : zRank M (X∩F)=0 := by simp [hd,zRank]
    omega
  have K := zRank_contract_add M hF (show (M.E\F)\(X\F)⊆M.E\F from sdiff_subset)
  rw [YC] at K
  apply (rankConnected_iff_circuitConnected M).mpr hm X (M.E\X)
  have hC : (M.E\X).Nonempty := by
    obtain ⟨i,hi,hx⟩ := Set.exists_of_ssubset hX
    exact ⟨i,hi,hx⟩
  refine ⟨hne,hC,disjoint_sdiff_right,union_sdiff_cancel hX.subset,?_⟩
  omega

#print axioms crowding_strict_from_local_split
end KiwiLean.Speyer.Structure.Cells
