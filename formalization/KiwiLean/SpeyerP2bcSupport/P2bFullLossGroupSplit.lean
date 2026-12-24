module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalComponents
public import KiwiLean.SpeyerP2bcSupport.P2bReserveBalancedInvariant

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem fullLoss_complement_rank_add (M : Matroid E) {B H X : Set E}
    (hX : FullLoss M B H X) (hd : Disjoint H B) (hE : H∪B=M.E) :
    zRank (M ／ X) (H\X)+zRank (M ／ X) B=zRank (M ／ X) (M ／ X).E := by
  have hH : H⊆M.E := hE ▸ subset_union_left
  have hs : X⊆M.E := hX.1.trans hH
  have eg : (M.E\X)∪X=M.E := sdiff_union_of_subset hs
  have eH : (H\X)∪X=H := sdiff_union_of_subset hX.1
  have rk := zRank_contract_add M hs (Subset.rfl : M.E\X⊆M.E\X)
  have rl := zRank_contract_add M hs (sdiff_subset_sdiff_left hH : H\X⊆M.E\X)
  have rb := zRank_contract_add M hs
    (subset_sdiff.mpr ⟨hE ▸ subset_union_right,(hd.mono_left hX.1).symm⟩ : B⊆M.E\X)
  rw [eg] at rk
  rw [eH] at rl
  rw [union_comm] at rb
  have E' := hX.2
  unfold rankLoss at E'
  rw [hE] at E'
  rw [contract_ground]
  omega

theorem fullLoss_balanced_factor_zRank (M : Matroid E) {B H X : Set E}
    (hX : FullLoss M B H X) (hd : Disjoint H B) (hE : H∪B=M.E) :
    let Q := M ／ X
    let L := (M ↾ H) ／ X
    let R := M ／ H
    let d : Disjoint L.E R.E := by
      rw [contract_ground,contract_ground,restrict_ground_eq,←hE]
      exact disjoint_sdiff_right.mono_left sdiff_subset
    Q=L.disjointSum R d := by
  intro Q L R d
  have eqU : (H\X)∪B = Q.E := by
    change (H\X)∪B = (M ／ X).E
    rw [contract_ground,←hE]
    ext x; have H := @hX.1 x; have K := (Set.disjoint_left.mp hd) (a:=x)
    simp only [mem_sdiff,mem_union]; tauto
  have em : (M ／ H).E=B := by
    rw [contract_ground,←hE]
    ext x; have K := (Set.disjoint_left.mp hd) (a:=x); simp only [mem_sdiff,mem_union]; tauto
  have lg : L.E=H\X := by rw [contract_ground,restrict_ground_eq]
  have rg : R.E=B := em
  have le : L=Q ↾ (H\X) := restrict_contract_eq_contract_restrict M hX.1
  have re : R=Q ↾ B := by
    apply matroid_eq_of_zRanks (rg.trans restrict_ground_eq.symm)
    intro Z hZ
    have H := fullLoss_exterior_contraction_ranks M hX (rg ▸ hZ) hd hE
    rw [show zRank (Q ↾ B) Z=zRank Q Z by
      simp only [zRank,Q.restrict_eRk_eq (rg ▸ hZ)]]
    exact H.symm
  have hRs := fullLoss_complement_rank_add M hX hd hE
  by_cases hn : (H\X).Nonempty ∧ B.Nonempty
  · have hs : RankSplit (zRank Q) Q.E (H\X) B :=
      ⟨hn.1,hn.2,d.mono (lg.symm ▸ Subset.rfl) (rg.symm ▸ Subset.rfl),eqU,hRs⟩
    rw [rankSplit_eq_disjointSum hs]
    congr 1 <;> first | exact le.symm | exact re.symm
  · have H : H\X=∅ ∨ B=∅ := by
      simpa only [not_and_or,Set.not_nonempty_iff_eq_empty] using hn
    rcases H with h|h
    · have hL : L.E=∅ := lg.trans h
      have hR : R.E=Q.E := by simp [←eqU,rg,h]
      have hRE : R=Q := by rw [re,←rg,hR,restrict_ground_eq_self]
      apply matroid_eq_of_zRanks
      · rw [disjointSum_ground_eq,hL,empty_union,hR]
      · intro Z hZ
        have hI : Z⊆R.E := hR.symm ▸ hZ
        have K := congrArg (fun M : Matroid E=>zRank M Z)
          (restrict_disjointSum_right_explicit L R d)
        rw [show zRank ((L.disjointSum R d) ↾ R.E) Z = zRank (L.disjointSum R d) Z by
          simp only [zRank,(L.disjointSum R d).restrict_eRk_eq hI]] at K
        exact (congrArg (fun M : Matroid E=>zRank M Z) hRE).symm.trans K.symm
    · have hR : R.E=∅ := rg.trans h
      have hL : L.E=Q.E := by simp [←eqU,lg,h]
      have hLE : L=Q := by rw [le,←lg,hL,restrict_ground_eq_self]
      apply matroid_eq_of_zRanks
      · rw [disjointSum_ground_eq,hR,union_empty,hL]
      · intro Z hZ
        have hI : Z⊆L.E := hL.symm ▸ hZ
        have K := congrArg (fun M : Matroid E=>zRank M Z)
          (restrict_disjointSum_left_explicit L R d)
        rw [show zRank ((L.disjointSum R d) ↾ L.E) Z = zRank (L.disjointSum R d) Z by
          simp only [zRank,(L.disjointSum R d).restrict_eRk_eq hI]] at K
        exact (congrArg (fun M : Matroid E=>zRank M Z) hLE).symm.trans K.symm

#print axioms fullLoss_balanced_factor_zRank
end KiwiLean.Speyer.Structure.Cells
