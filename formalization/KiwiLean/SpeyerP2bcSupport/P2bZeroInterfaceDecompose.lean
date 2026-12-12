module

public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedFaceBases
public import KiwiLean.SpeyerP2bcSupport.MarkedReceivers

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Matroid
open scoped Classical

variable {E : Type*} [Finite E]

def withReceiverMark {H : Set E} (F : Set H) : Set (Option H) :=
  insert none (Option.some '' F)

theorem marked_basis_saturates_cut_iff (M : Matroid E) (B H : Set E)
    {F : Set H} (hF : cutIsFull M B H F) {U : Set (Option H)}
    (hU : (fullLossMarkedMatroid M B H).IsBase U) :
    (fullLossMarkedMatroid M B H).IsBasis (U∩withReceiverMark F) (withReceiverMark F) ↔
      someBasisScore U F+markedBasisScore U=cutOldRank M H F := by
  let S := fullLossMarkedMatroid M B H
  have K : zRank S (withReceiverMark F)=cutOldRank M H F := by
    change zRank (fullLossMarkedMatroid M B H) (insert none (Option.some '' F))=_
    rw [markedWithNew_rank,ite_eq_left (show FullLoss M B H (Subtype.val '' F) from hF),add_zero,cutOldRank_eq]
  have C : zCard (U∩withReceiverMark F)=someBasisScore U F+markedBasisScore U :=
    markedBasisScore_eq_card U F
  constructor
  · intro h
    exact C.symm.trans ((zRank_eq_zCard_of_basis h).symm.trans K)
  · intro h
    exact basis_of_indep_card_eq (hU.indep.inter_right _) inter_subset_right
      (fullLossMarked_ground M B H ▸ subset_univ _) (C.trans (h.trans K.symm))

theorem zeroInterface_nested_cut_base_condition (M : Matroid E) (B H : Set E)
    {F G : Set H} (hF : cutIsFull M B H F) (hG : cutIsFull M B H G) (hFG : F⊆G)
    {U : Set (Option H)} (hU : (fullLossMarkedMatroid M B H).IsBase U)
    (hUF : someBasisScore U F+markedBasisScore U=cutOldRank M H F) :
    someBasisScore U G+markedBasisScore U=cutOldRank M H G ↔
    ((fullLossMarkedMatroid M B H) ／ withReceiverMark F).IsBasis
      ((U\withReceiverMark F)∩(withReceiverMark G\withReceiverMark F))
      (withReceiverMark G\withReceiverMark F) := by
  have hFG' : withReceiverMark F⊆withReceiverMark G :=
    insert_subset_insert (image_mono hFG)
  rw [←marked_basis_saturates_cut_iff M B H hG hU]
  exact saturated_base_nested_iff_exterior _ hFG' (fullLossMarked_ground M B H ▸ subset_univ _)
    hU ((marked_basis_saturates_cut_iff M B H hF hU).mpr hUF)

#print axioms zeroInterface_nested_cut_base_condition
end KiwiLean.Speyer.Structure.Penultimate
