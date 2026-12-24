module

public import KiwiLean.SpeyerP2bcSupport.P2bSignedGate

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical

variable {E : Type*} [Finite E]

noncomputable def packedCutWeight (M : Matroid E) (B C X : Set E) : ℤ :=
  2*zRank M X-zCard (B∩X)-zCard (C∩X)

theorem packedCutWeight_nonnegative (M : Matroid E) {B C : Set E}
    (hB : M.IsBase B) (hC : M.IsBase C) (X : Set E) : 0 ≤ packedCutWeight M B C X := by
  have P (I : Set E) (hI : M.IsBase I) : zCard (I∩X)≤zRank M X := by
    rw [←zRank_eq_zCard_of_basis (hI.indep.inter_right X).isBasis_self]
    exact zRank_mono M inter_subset_right
  unfold packedCutWeight
  have A := P B hB
  have B' := P C hC
  omega

theorem packedCutWeight_deficit_and_residual (M : Matroid E) {B C : Set E}
    (hd : Disjoint B C) (X : Set E) (hX : X⊆M.E) :
    packedCutWeight M B C X =
      2*zRank M X-zCard X+zCard ((M.E\(B∪C))∩X) := by
  let R := M.E\(B∪C)
  have U : (B∩X)∪(C∩X)∪(R∩X)=X := by
    ext x
    have H := @hX x
    simp only [R,mem_union,mem_inter_iff,mem_sdiff]
    tauto
  have dBC : Disjoint (B∩X) (C∩X) := hd.mono inter_subset_left inter_subset_left
  have dR : Disjoint ((B∩X)∪(C∩X)) (R∩X) := by
    apply disjoint_left.mpr
    intro x h hn
    rcases h with h | h
    · exact hn.1.2 (Or.inl h.1)
    · exact hn.1.2 (Or.inr h.1)
  have H := zCard_union dR
  rw [U,zCard_union dBC] at H
  unfold packedCutWeight
  change _ = _ + zCard (R∩X)
  omega

theorem packed_residual_card (M : Matroid E) {B C : Set E}
    (hB : M.IsBase B) (hC : M.IsBase C) (hBC : Disjoint B C) :
    zCard (M.E\(B∪C)) = zCard M.E - 2*zRank M M.E := by
  let R := M.E\(B∪C)
  have he : (B∪C)⊆M.E := union_subset hB.subset_ground hC.subset_ground
  have E := zCard_union (disjoint_sdiff_left : Disjoint R (B∪C))
  rw [sdiff_union_of_subset he,zCard_union hBC] at E
  have hbr := zRank_eq_zCard_of_basis hB.isBasis_ground
  have hcr := zRank_eq_zCard_of_basis hC.isBasis_ground
  change zCard R = _
  dsimp only [R] at E ⊢
  omega

theorem packedCutWeight_zero_of_zero_terminal_excess (M : Matroid E) {B C F : Set E}
    (hB : M.IsBase B) (hC : M.IsBase C) (hBC : Disjoint B C) (hF : F⊆M.E)
    (h₀ : zCard ((M ／ F).E)=2*zRank (M ／ F) (M ／ F).E) :
    packedCutWeight M B C F = 0 := by
  let R := M.E\(B∪C)
  have P := packedCutWeight_nonnegative M hB hC F
  have Q := packedCutWeight_deficit_and_residual M hBC F hF
  change packedCutWeight M B C F = 2*zRank M F-zCard F+zCard (R∩F) at Q
  have E := packed_residual_card M hB hC hBC
  change zCard R = _ at E
  have H := zRank_contract_add M hF (show M.E\F⊆M.E\F from Subset.rfl)
  rw [sdiff_union_of_subset hF,←contract_ground] at H
  have D := zCard_union (disjoint_sdiff_left : Disjoint (M.E\F) F)
  rw [sdiff_union_of_subset hF,←contract_ground] at D
  have I : zCard (R∩F)≤zCard R := by
    unfold zCard
    exact_mod_cast ENat.toNat_le_toNat (encard_le_encard (inter_subset_left : R∩F⊆R)) (finite_encard _)
  omega

#print axioms packedCutWeight_zero_of_zero_terminal_excess
#print axioms packedCutWeight_deficit_and_residual
end KiwiLean.Speyer.Structure.Cells
