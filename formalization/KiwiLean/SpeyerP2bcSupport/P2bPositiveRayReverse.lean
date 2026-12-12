module

public import KiwiLean.SpeyerP2bcSupport.P2bPositiveTerminalUnique

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem tight_flat_of_deficit_bound (M : Matroid E) {X : Set E} (hX : X⊆M.E)
    (hx : X.Nonempty) (h : ∀ Y⊆M.E, Y.Nonempty → rankDeficit M X ≤ rankDeficit M Y) :
    M.IsFlat X := by
  apply isFlat_iff_closure_eq.mpr
  have K := M.subset_closure X hX
  by_contra he
  have e : X ⊂ M.closure X := K.ssubset_of_ne (Ne.symm he)
  have hc : zCard X<zCard (M.closure X) := by
    simp only [zCard_ncard]
    exact_mod_cast ncard_lt_ncard e
  have eq : zRank M (M.closure X)=zRank M X := by simp [zRank]
  have bd := h (M.closure X) (M.closure_subset_ground _) (hx.mono K)
  unfold rankDeficit at bd
  omega

theorem positiveRayAnchor_reverse (M : Matroid E) {H X : Set E}
    (hg : PositiveRayGroup M H)
    (hX : TightFullLoss M (M.E\H) H X)
    (hq : rankTop (M ／ X)≠0) :
    positiveRayAnchor M X=H := by
  let Q := M ／ X
  let B := M.E\H
  let A := H\X
  have g : Q.E=M.E\X := contract_ground _ _
  have ps : H⊆M.E := hg.2.1.subset
  have fH := hX.2.1.1
  have hs : X⊆M.E := fH.trans ps
  have hd : Disjoint H B := disjoint_sdiff_right
  have he : H∪B=M.E := by rw [union_comm,sdiff_union_of_subset ps]
  have bn : B.Nonempty := by
    obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset hg.2.1
    exact ⟨i,hi,hn⟩
  have ae : A∪B=Q.E := by
    rw [g,←he]
    ext i
    have H := @fH i
    have HD := (Set.disjoint_left.mp hd) (a:=i)
    simp only [A,mem_sdiff,mem_union]; tauto
  have be : (M ／ H).E=B := contract_ground _ _
  have tr : M ／ H=Q ↾ B := by
    apply matroid_eq_of_zRanks (be.trans restrict_ground_eq.symm)
    intro Y hY
    have p : zRank (Q ↾ B) Y=zRank Q Y := by simp only [zRank,Q.restrict_eRk_eq (be ▸ hY)]
    rw [p]
    exact (fullLoss_exterior_contraction_ranks M hX.2.1 (show Y⊆B from be ▸ hY) hd he).symm
  have bq : B⊆Q.E := ae ▸ subset_union_right
  have ne : Q.E.Nonempty := bn.mono bq
  have clean : cleanGround Q := by
    by_contra h
    apply hq
    change rankTop Q=0
    simp [rankTop,actualG,ne.ne_empty,h]
  have eq : terminalPart Q (positiveTerminal Q)=B := by
    by_cases h : A.Nonempty
    · have hR : RankSplit (zRank Q) Q.E A B :=
        ⟨h,bn,hd.mono_left sdiff_subset,ae,fullLoss_complement_rank_add M hX.2.1 hd he⟩
      have K := tight_terminalDeficit M fH (Subset.rfl : A⊆H\X)
      have UA : A∪X=H := sdiff_union_of_subset fH
      rw [UA,←hX.2.2,sub_self] at K
      have r : ((M ↾ H) ／ X)=Q ↾ A := restrict_contract_eq_contract_restrict M fH
      have eh : zRank (Q ↾ A) A=zRank Q A := by simp only [zRank,Q.restrict_eRk_eq Subset.rfl]
      rw [r,eh] at K
      exact terminal_positive_part_eq_of_balanced_split Q hR clean hq (by omega)
        (tr ▸ hg.2.2.2.2.2)
    · have eA : A=∅ := not_nonempty_iff_eq_empty.mp h
      have BQ : B=Q.E := by simpa [eA] using ae
      have QH : M ／ H=Q := by rw [tr,BQ,restrict_ground_eq_self]
      have pp : ∀ q : TerminalIdx Q,0 < zCard (terminalBlock Q q)-2*zRank Q (terminalBlock Q q) :=
        QH ▸ hg.2.2.2.2.2
      let : Fintype (TerminalIdx Q) := Fintype.ofFinite _
      have V : positiveTerminal Q=(Finset.univ : Finset (TerminalIdx Q)) := by ext i; exact (positiveTerminal_mem Q i).trans (iff_of_true (pp i) (Finset.mem_univ _))
      rw [V,terminalPart_univ,BQ]
  change M.E\terminalPart Q (positiveTerminal Q)=H
  rw [eq,Set.sdiff_sdiff_right_self,inter_eq_right.mpr ps]

#print axioms positiveRayAnchor_reverse
end KiwiLean.Speyer.Structure.Cells
