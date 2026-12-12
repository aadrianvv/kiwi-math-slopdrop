module

public import KiwiLean.SpeyerP2bcSupport.P2bBalancedTerminalSupport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem packed_deficit_bracket_identity (M : Matroid E) {I J F : Set E}
    (_hI : M.IsBase I) (_hJ : M.IsBase J) (hd : Disjoint I J) (hf : F⊆M.E) :
    2*zRank M F-zCard (I∩F)-zCard (J∩F) =
      rankDeficit M F + zCard ((M.E\(I∪J))∩F) := by
  let R := M.E\(I∪J)
  have s (i : E) (h : i∈F) : i∈I ∨ i∈J ∨ i∈R := by
    have H := hf h
    simp only [R,mem_sdiff,mem_union]
    tauto
  have E' : ((I∩F)∪(J∩F))∪(R∩F)=F := by
    ext i
    have h := s i
    simp only [mem_union,mem_inter_iff]
    tauto
  have hIR : Disjoint ((I∩F)∪(J∩F)) (R∩F) := by
    rw [Set.disjoint_left]
    intro i hi hj
    have H : i∉I∪J := hj.1.2
    exact H (hi.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1))
  have A := zCard_union (hd.mono inter_subset_left inter_subset_left :
    Disjoint (I∩F) (J∩F))
  have B := zCard_union hIR
  rw [E',A] at B
  change _ = 2*zRank M F-zCard F+zCard (R∩F)
  omega

theorem packed_deficit_bracket_le_terminal_excess (M : Matroid E) {I J F : Set E}
    (hI : M.IsBase I) (hJ : M.IsBase J) (hd : Disjoint I J) (hf : F⊆M.E) :
    2*zRank M F-zCard (I∩F)-zCard (J∩F) ≤
      zCard ((M ／ F).E)-2*zRank (M ／ F) (M ／ F).E := by
  have a : (I∩F)∪(I\F)=I := inter_union_sdiff I F
  have b : (J∩F)∪(J\F)=J := inter_union_sdiff J F
  have ca := zCard_union (disjoint_sdiff_right.mono_left inter_subset_right :
    Disjoint (I∩F) (I\F))
  have cb := zCard_union (disjoint_sdiff_right.mono_left inter_subset_right :
    Disjoint (J∩F) (J\F))
  rw [a,card_base_to_rank M hI] at ca
  rw [b,card_base_to_rank M hJ] at cb
  have c := zCard_union (hd.mono sdiff_subset sdiff_subset : Disjoint (I\F) (J\F))
  have bd : zCard ((I\F)∪(J\F)) ≤ zCard (M.E\F) := by
    simp only [zCard_ncard]
    exact_mod_cast ncard_le_ncard (union_subset (sdiff_subset_sdiff_left hI.subset_ground)
      (sdiff_subset_sdiff_left hJ.subset_ground))
  have rk := zRank_contract_add M hf (Subset.rfl : M.E\F⊆M.E\F)
  rw [sdiff_union_of_subset hf] at rk
  rw [contract_ground]
  omega

theorem packed_deficit_bracket_nonneg (M : Matroid E) {I J F : Set E}
    (hI : M.IsBase I) (hJ : M.IsBase J) :
    0 ≤ 2*zRank M F-zCard (I∩F)-zCard (J∩F) := by
  have A := indep_card_le_rank (hI.indep.inter_right F) inter_subset_right
  have B := indep_card_le_rank (hJ.indep.inter_right F) inter_subset_right
  omega

#print axioms packed_deficit_bracket_le_terminal_excess
end KiwiLean.Speyer.Structure.Cells
