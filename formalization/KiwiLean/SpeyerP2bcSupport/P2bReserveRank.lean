module

public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedCrosscut

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem rankSplit_lift_unchanged_contraction (M : Matroid E) {F C : Set E}
    (hF : F⊆M.E) (hFn : F.Nonempty) (hC : C⊆(M ／ F).E) (hCn : C.Nonempty)
    (hCeq : zRank M C=zRank (M ／ F) C)
    (hSplit : zRank (M ／ F) C + zRank (M ／ F) ((M ／ F).E\C) =
      zRank (M ／ F) (M ／ F).E) :
    RankSplit (zRank M) M.E C (M.E\C) := by
  have hCE : C⊆M.E := hC.trans (contract_ground_subset_ground M F)
  have hc : Disjoint C F := by
    rw [contract_ground] at hC
    exact disjoint_sdiff_left.mono_left hC
  refine ⟨hCn,?_,disjoint_sdiff_right,?_,?_⟩
  · exact hFn.mono (fun _ hx => ⟨hF hx,fun hn => Set.disjoint_left.mp hc hn hx⟩)
  · rw [union_comm,sdiff_union_of_subset hCE]
  · have hJ : ((M ／ F).E\C)∪F=M.E\C := by
      rw [contract_ground]
      ext x
      have H := @hF x
      have G (hx : x∈F) : x∉C := fun hn => Set.disjoint_left.mp hc hn hx
      simp only [mem_union,mem_sdiff]
      tauto
    have X := zRank_contract_add M hF
      (show (M ／ F).E\C⊆M.E\F by rw [←contract_ground]; exact sdiff_subset)
    have Y := zRank_contract_add M hF (show (M ／ F).E⊆M.E\F by rw [contract_ground])
    rw [hJ] at X
    rw [contract_ground,sdiff_union_of_subset hF,←contract_ground] at Y
    omega

#print axioms rankSplit_lift_unchanged_contraction
end KiwiLean.Speyer.Structure.Cells
