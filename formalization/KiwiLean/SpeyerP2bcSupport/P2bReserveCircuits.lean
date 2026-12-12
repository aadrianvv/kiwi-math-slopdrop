module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveRank
public import KiwiLean.SpeyerP2bcSupport.P2bActivityCircuits

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical

variable {E : Type*} [Finite E]

theorem balanced_extension_dilworth_circuit_internal
    (M : Matroid E) (hm : CircuitConnected M) {F H : Set E}
    (hFn : F.Nonempty) (hFH : F⊆H) (hHE : H⊆M.E)
    (hNL : ∀ e∈(M ↾ H).E,(M ↾ H).IsNonloop e)
    (hBal : ∀ X ⊆ H\F,zCard X≤2*zRank ((M ↾ H) ／ F) X)
    (hBalEq : ∀ X ⊆ H\F,zCard X=2*zRank ((M ↾ H) ／ F) X →
      zRank ((M ↾ H) ／ F) X + zRank ((M ↾ H) ／ F) ((H\F)\X) =
        zRank ((M ↾ H) ／ F) (H\F))
    (hSpl : zRank (M ／ F) (H\F) + zRank (M ／ F) (M.E\H) =
      zRank (M ／ F) (M ／ F).E)
    {C : Set E} (hC : (diagonalDilworth (M ↾ H) hNL).IsCircuit C) : C⊆F := by
  let N := M ↾ H
  let Q := M ／ F
  have hCsub : C⊆H := hC.subset_ground
  have hFE := hFH.trans hHE
  have hCeq : zCard C=2*zRank N C := diagonal_circuit_count N hNL hC
  have hq : N ／ F = Q ↾ (H\F) := by
    exact restrict_contract_eq_contract_restrict M hFH
  have rq (X : Set E) (hX : X⊆H\F) : zRank (N ／ F) X=zRank Q X := by
    rw [hq]
    simp only [zRank,restrict_eRk_eq _ hX]
  by_contra hn
  let Y := C\F
  have hY : Y⊆H\F := sdiff_subset_sdiff_left hCsub
  have hYX : Y∪F=C∪F := by
    ext x; simp only [Y,mem_union,mem_sdiff]; tauto
  have hR := zRank_contract_add N hFH hY
  rw [hYX] at hR
  have ecard := zCard_union (disjoint_sdiff_left : Disjoint Y F)
  rw [hYX] at ecard
  change zCard (C∪F) = zCard Y+zCard F at ecard
  have hB := hBal Y hY
  change zCard Y ≤ 2*zRank (N ／ F) Y at hB
  have hS := zRank_submod N C F
  change zRank Q (H\F) + zRank Q (M.E\H) = zRank Q Q.E at hSpl
  have cardCF : zCard (C∪F)+zCard (C∩F)=zCard C+zCard F := by
    unfold zCard
    exact_mod_cast ncard_union_add_ncard_inter C F
  have Ycard : zCard Y = zCard C-zCard (C∩F) := by omega
  by_cases hI : (C∩F).Nonempty
  · have hlt : C∩F ⊂ C := inter_subset_left.ssubset_of_ne (fun e => hn (e ▸ inter_subset_right))
    have hD := ((diagonalDilworth_indep N hNL _).mp (hC.ssubset_indep hlt)).2 _ Subset.rfl hI
    omega
  · have hCF : Disjoint C F := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hI)
    have hYC : Y=C := by
      apply Subset.antisymm sdiff_subset
      exact fun _ hx => ⟨hx,fun hf=>Set.disjoint_left.mp hCF hx hf⟩
    have hI0 : zRank N (C∩F)=0 := by rw [not_nonempty_iff_eq_empty.mp hI]; simp [zRank]
    rw [hYC] at hR hB hY
    have e : zRank (N ／ F) C=zRank N C := by omega
    have hS' := hBalEq C hY (hCeq.trans (by rw [e]))
    rw [rq C hY,rq _ sdiff_subset,rq _ Subset.rfl] at hS'
    have hU : (H\F)∪(M.E\H)=Q.E := by
      rw [contract_ground]
      ext x
      have hh := @hHE x
      have hf := @hFH x
      simp only [mem_sdiff,mem_union]
      tauto
    have hDis : Disjoint (H\F) (M.E\H) := disjoint_sdiff_right.mono_left sdiff_subset
    have hL : ((H\F)\C) ∪ (M.E\H) = Q.E\C := by
      rw [←hU]
      ext x
      have hx := @hCsub x
      simp only [mem_sdiff,mem_union]
      tauto
    have ha := rank_split_additive (by simp [zRank]) (zRank_submod Q)
      hDis (hU.symm ▸ hSpl) (X:=(H\F)\C) (Y:=M.E\H) sdiff_subset Subset.rfl
    rw [hL] at ha
    have hQ : zRank Q C + zRank Q (Q.E\C)=zRank Q Q.E := by omega
    have hME : zRank M C=zRank Q C := by
      rw [←rq C hY,e]
      simp only [N,zRank,restrict_eRk_eq _ hCsub]
    exact ((rankConnected_iff_circuitConnected M).mpr hm) C (M.E\C)
      (rankSplit_lift_unchanged_contraction M hFE hFn
        (by rw [contract_ground]; exact hY.trans (sdiff_subset_sdiff_left hHE)) hC.nonempty hME hQ)

#print axioms balanced_extension_dilworth_circuit_internal
end KiwiLean.Speyer.Structure.Cells
