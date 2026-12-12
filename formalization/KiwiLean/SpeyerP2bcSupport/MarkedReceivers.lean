module

public import KiwiLean.SpeyerP2bcSupport.ReceiverBasePacking
public import KiwiLean.SpeyerP2bcSupport.TopDeficit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

theorem fullLossMarked_ground (M : Matroid E) (B H : Set E) :
    (fullLossMarkedMatroid M B H).E = univ := rfl

theorem markedReceiver_no_loop_or_coloop (M : Matroid E) (hM : CircuitConnected M) {B H : Set E}
    (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E) :
    (fullLossMarkedMatroid M B H).IsNonloop none ∧ ¬(fullLossMarkedMatroid M B H).IsColoop none := by
  let S := fullLossMarkedMatroid M B H
  have hrk := markedWithNew_rank M B H (∅ : Set H)
  have he := fullLoss_empty_not_of_connected M hM hB hH hd hE
  have H1 : zRank S {none}=1 := by simpa [he,zRank] using hrk
  constructor
  · rw [←eRk_singleton_eq_one_iff]
    unfold zRank at H1
    have H2 : (S.eRk {none}).toNat = 1 := by exact_mod_cast H1
    have ht := ENat.natCast_toNat (finite_eRk S {none})
    rw [H2] at ht
    exact ht.symm
  · have E : zRank S (Option.some '' (univ : Set H)) = zRank S S.E := by
      rw [markedOld_rank,fullLossMarked_ground,markedExtension_rank_preserving]
      have hU : Subtype.val '' (univ : Set H) = H := by ext i; simp
      rw [hU]
    have hn : none ∉ (Option.some '' (univ : Set H)) := by rintro ⟨i,_,h⟩; cases h
    obtain ⟨I,hI⟩ := S.exists_isBasis (Option.some '' (univ : Set H)) (by simp [S,fullLossMarked_ground])
    have Hi : S.IsBase I := by
      have K := zRank_eq_zCard_of_basis hI
      rw [E] at K
      exact isBasis_ground_iff.mp
        (KiwiLean.Speyer.Penultimate.basis_of_indep_card_eq hI.indep hI.indep.subset_ground Subset.rfl K.symm)
    intro hc
    exact hn (hI.subset (hc.mem_of_isBase Hi))

#print axioms markedReceiver_no_loop_or_coloop
end KiwiLean.Speyer.Structure.Penultimate
