module

public import KiwiLean.SpeyerP2bcSupport.OccupationIntersection

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

theorem fullLoss_iff_exterior_split (M : Matroid E) {B H X : Set E}
    (hX : X⊆H) (hB : B.Nonempty) (hne : (H\X).Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E) :
    FullLoss M B H X ↔ RankSplit (zRank (M ／ X)) (M ／ X).E (H\X) B := by
  have UX : (H\X)∪X=H := by rw [sdiff_union_self,union_eq_self_of_subset_right hX]
  have hHX : H⊆M.E := hE ▸ subset_union_left
  have hBX : B⊆M.E := hE ▸ subset_union_right
  have dis : Disjoint (H\X) B := hd.mono_left sdiff_subset
  have bu : (H\X)∪B=(M ／ X).E := by
    rw [contract_ground,←hE,union_sdiff_distrib,sdiff_eq_left.mpr ((hd.mono_left hX).symm)]
  have hA := zRank_contract_add M (hX.trans hHX) (sdiff_subset_sdiff_left hHX : H\X⊆M.E\X)
  have hB' := zRank_contract_add M (hX.trans hHX) (subset_sdiff.mpr ⟨hBX,(hd.mono_left hX).symm⟩ : B⊆M.E\X)
  have hU := zRank_contract_add M (hX.trans hHX) (Subset.rfl : M.E\X⊆M.E\X)
  rw [sdiff_union_of_subset (hX.trans hHX)] at hU
  rw [UX] at hA
  rw [union_comm B X] at hB'
  rw [←contract_ground] at hU
  constructor
  · intro h
    have H := h.2
    unfold rankLoss at H
    rw [hE] at H
    exact ⟨hne,hB,dis,bu,by omega⟩
  · intro H
    have HR := H.2.2.2.2
    refine ⟨hX,?_⟩
    unfold rankLoss
    rw [hE]
    omega

#print axioms fullLoss_iff_exterior_split
end KiwiLean.Speyer.Structure.Penultimate
