module

public import KiwiLean.SpeyerP2bcSupport.P2cTwoSumActual

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set Polynomial
open scoped BigOperators Classical
variable {E : Type*} [Finite E]

def twoSepFactorEmbedding (A : Set E) (p : E) (hp : p∉A) : Option A ↪ E :=
  ⟨fun i => i.elim p Subtype.val, by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        change p=b.val at he
        exact (hp (he.symm ▸ b.property)).elim
    | some a =>
      cases y with
      | none =>
        change a.val=p at he
        exact (hp (he ▸ a.property)).elim
      | some b => exact congrArg some (Subtype.ext he)⟩

theorem twoSepSide_rank_eq (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B) :
    zRank (twoSepSide M A B) (twoSepSide M A B).E=zRank M A := by
  rw [twoSepSide_ground,twoSepSide_mark_rank M h Subset.rfl,proper_two_sep_rank_loss_full M h]
  ring

theorem twoSepSide_small (M : Matroid E) {A B : Set E} (h : ProperTwoSeparation M A B) :
    (twoSepSide M A B).E.ncard < M.E.ncard ∧ (twoSepSide M A B).eRank.toNat≤ M.eRank.toNat := by
  refine ⟨?_,?_⟩
  · rw [twoSepSide_card,←h.2.1,ncard_union_eq h.1]
    have := h.2.2.2.1
    omega
  · have H := zRank_mono M (show A⊆M.E from h.2.1 ▸ subset_union_left)
    rw [←twoSepSide_rank_eq M h] at H
    simpa only [zRank,eRk_ground,Int.ofNat_le] using H

theorem actualG_proper_twoSep_induction (M : Matroid E) {A B : Set E}
    (h : ProperTwoSeparation M A B) (hm : CircuitConnected M) (hc : cleanGround M) :
    ∃ (L R : Matroid E), L.E.Nonempty ∧ R.E.Nonempty ∧ L.E.ncard < M.E.ncard ∧ R.E.ncard < M.E.ncard ∧
      L.eRank.toNat ≤ M.eRank.toNat ∧ R.eRank.toNat ≤ M.eRank.toNat ∧
      actualG L*actualG R=X*actualG M := by
  have ha := h.2.2.1
  have hb := h.2.2.2.1
  obtain ⟨a,haA⟩ := (ncard_pos (s:=A)).mp (by omega)
  obtain ⟨b,hbB⟩ := (ncard_pos (s:=B)).mp (by omega)
  let f := twoSepFactorEmbedding A b (fun H => (Set.disjoint_left.mp h.1) H hbB)
  let g := twoSepFactorEmbedding B a (fun H => (Set.disjoint_left.mp h.1) haA H)
  let P := fullLossMarkedMatroid M B A
  let Q := fullLossMarkedMatroid M A B
  let L := P.mapEmbedding f
  let R := Q.mapEmbedding g
  let L' := twoSepSide M A B
  let R' := twoSepSide M B A
  have hP : P.E=univ := FiniteRankAxioms.matroid_ground _
  have hQ : Q.E=univ := FiniteRankAxioms.matroid_ground _
  have hLP : L.E.ncard=P.E.ncard := Set.ncard_image_of_injective _ f.injective
  have hRQ : R.E.ncard=Q.E.ncard := Set.ncard_image_of_injective _ g.injective
  have hLP' : L'.E.ncard=P.E.ncard := Set.ncard_image_of_injective _ (twoSepIncl A).injective
  have hRQ' : R'.E.ncard=Q.E.ncard := Set.ncard_image_of_injective _ (twoSepIncl B).injective
  have hPc : CircuitConnected P := (rankConnected_iff_circuitConnected _).mp
    (marked_twoSep_factor_connected M ((rankConnected_iff_circuitConnected _).mpr hm) h)
  have hQc : CircuitConnected Q := (rankConnected_iff_circuitConnected _).mp
    (marked_twoSep_factor_connected M ((rankConnected_iff_circuitConnected _).mpr hm) (proper_two_sep_rank_swap M h))
  have hPsz : 1< P.E.ncard := by rw [←hLP',twoSepSide_card]; omega
  have hQsz : 1< Q.E.ncard := by rw [←hRQ',twoSepSide_card]; omega
  have cP : cleanGround P := fun i hi => connected_nonloop_and_noncoloop P hPc hPsz hi
  have cQ : cleanGround Q := fun i hi => connected_nonloop_and_noncoloop Q hQc hQsz hi
  have hLe : actualG L=actualG L' :=
    (actualG_mapEmbedding_clean P f cP hPc).trans (actualG_mapEmbedding_clean P (twoSepIncl A) cP hPc).symm
  have hRe : actualG R=actualG R' :=
    (actualG_mapEmbedding_clean Q g cQ hQc).trans (actualG_mapEmbedding_clean Q (twoSepIncl B) cQ hQc).symm
  have rL : L.eRank=P.eRank := P.eRank_map f.injective.injOn
  have rR : R.eRank=Q.eRank := Q.eRank_map g.injective.injOn
  have rL' : L'.eRank=P.eRank := P.eRank_map (twoSepIncl A).injective.injOn
  have rR' : R'.eRank=Q.eRank := Q.eRank_map (twoSepIncl B).injective.injOn
  have sL := twoSepSide_small M h
  have sR := twoSepSide_small M (proper_two_sep_rank_swap M h)
  refine ⟨L,R,(ncard_pos (s:=L.E)).mp ?_,(ncard_pos (s:=R.E)).mp ?_,?_,?_,?_,?_,?_⟩
  · rw [hLP]; omega
  · rw [hRQ]; omega
  · rw [hLP,←hLP']; exact sL.1
  · rw [hRQ,←hRQ']; exact sR.1
  · rw [rL,←rL']; exact sL.2
  · rw [rR,←rR']; exact sR.2
  · rw [hLe,hRe]; exact actualG_proper_twoSep_product M h hm hc

#print axioms actualG_proper_twoSep_induction
end KiwiLean.Speyer.Structure.Cells
