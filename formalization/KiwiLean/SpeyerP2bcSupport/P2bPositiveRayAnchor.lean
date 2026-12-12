module

public import KiwiLean.SpeyerP2bcSupport.P2bComponentRetained

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def positiveRayAnchor (M : Matroid E) (F : Set E) : Set E :=
  M.E\terminalPart (M ／ F) (positiveTerminal (M ／ F))

def PositiveRayGroup (M : Matroid E) (H : Set E) : Prop :=
  H.Nonempty ∧ H⊂M.E ∧ M.IsFlat H ∧ intrinsicReserve (M ↾ H)≠0 ∧ rankTop (M ／ H)≠0 ∧
    ∀ q : TerminalIdx (M ／ H),
      0 < zCard (terminalBlock (M ／ H) q)-2*zRank (M ／ H) (terminalBlock (M ／ H) q)

theorem positiveRayAnchor_valid (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i)
    {F : Set E} (hFn : F.Nonempty) (hf : F⊂M.E)
    (hTop : rankTop (M ／ F)≠0) (hRes : intrinsicReserve (M ↾ F)≠0)
    (hEx : 0 < zCard (M ／ F).E-2*zRank (M ／ F) (M ／ F).E) :
    let H := positiveRayAnchor M F
    PositiveRayGroup M H ∧ TightFullLoss M (M.E\H) H F := by
  intro H
  let Q := M ／ F
  let B := terminalPart Q (positiveTerminal Q)
  have heQ : Q.E.Nonempty := by
    obtain ⟨e,he,hne⟩ := Set.exists_of_ssubset hf
    exact ⟨e,he,hne⟩
  have hc : cleanGround Q := by
    by_contra h
    apply hTop
    change rankTop Q=0
    simp [rankTop,actualG,heQ.ne_empty,h]
  have bt : B⊆Q.E := terminalPart_ground Q _
  have bg : B⊆M.E := bt.trans sdiff_subset
  have eqB : M.E\H=B := by
    change M.E\(M.E\B)=B
    rw [Set.sdiff_sdiff_right_self,inter_eq_right.mpr bg]
  have eqH : H∪B=M.E := sdiff_union_of_subset bg
  have hd : Disjoint H B := disjoint_sdiff_left
  obtain ⟨fl,hr,hlt⟩ := fullLoss_of_terminal_positive_complement M hf.subset
  change FullLoss M B H F at fl
  change M ／ H=Q ↾ B at hr
  change (M ↾ H) ／ F=Q ↾ (Q.E\B) at hlt
  have hb : B.Nonempty := by
    by_contra h
    have H' := (terminal_positive_complement_balanced Q hc hTop).1
    change zCard (Q.E\B)=2*zRank Q (Q.E\B) at H'
    rw [not_nonempty_iff_eq_empty.mp h,sdiff_empty] at H'
    change 0<zCard Q.E-2*zRank Q Q.E at hEx
    omega
  have fa : H⊂M.E := sdiff_subset.ssubset_of_ne (by
    intro e
    have H' : H=M.E := e
    have K : M.E\H=∅ := by rw [H',sdiff_self]
    exact hb.ne_empty (eqB.symm.trans K))
  have hfH := fl.1
  have hne : H.Nonempty := hFn.mono hfH
  have ht : rankTop (M ／ H)≠0 := by
    rw [hr,rankTop_terminalPart_product Q hc]
    exact Finset.prod_ne_zero_iff.mpr (fun j _=>terminal_component_top_nonzero Q hc hTop j)
  have hflat : M.IsFlat H := by
    apply flat_of_contract_nonloops M fa.subset
    rw [hr]
    intro i hi
    exact (clean_terminalPart Q hc _ i hi).1
  have hL : ∀ i∈(M ↾ H).E,(M ↾ H).IsNonloop i :=
    fun i hi=>restrict_isNonloop_iff.mpr ⟨hn _ (fa.subset hi),hi⟩
  have Qp : Q.E\B=H\F := by
    change (M.E\F)\B=(M.E\B)\F
    ext x; simp only [mem_sdiff]; tauto
  have Z (X : Set E) (hX : X⊆H\F) : zRank ((M ↾ H) ／ F) X=zRank Q X := by
    rw [hlt]
    exact congrArg (fun x : ℕ∞=>(x.toNat:ℤ)) (Q.restrict_eRk_eq (Qp.symm ▸ hX))
  have bal : zCard (H\F)=2*zRank ((M ↾ H) ／ F) (H\F) := by
    rw [Z _ Subset.rfl,←Qp]
    exact (terminal_positive_complement_balanced Q hc hTop).1
  obtain ⟨bd,add⟩ := terminal_balance_rank_ineq Q hc hTop
  change (∀ X⊆Q.E\B,zCard X≤2*zRank (Q ↾ (Q.E\B)) X) at bd
  change (∀ X⊆Q.E\B,zCard X=2*zRank (Q ↾ (Q.E\B)) X →
    zRank (Q ↾ (Q.E\B)) X+zRank (Q ↾ (Q.E\B)) ((Q.E\B)\X)=
      zRank (Q ↾ (Q.E\B)) (Q.E\B)) at add
  rw [←hlt,Qp] at bd add
  have Spl : zRank Q (H\F)+zRank Q (M.E\H)=zRank Q Q.E := by
    rw [eqB,←Qp,add_comm]
    exact terminalPart_rank_add Q (positiveTerminal Q)
  have rA : intrinsicReserve (M ↾ H)=intrinsicReserve (M ↾ F) := by
    apply intrinsicReserve_balanced_eq M hm hFn hfH fa.subset hL _ _ Spl bal hRes
    · exact bd
    · exact add
  refine ⟨⟨hne,fa,hflat,rA.symm ▸ hRes,ht,?_⟩,hFn,eqB.symm ▸ fl,?_⟩
  · rw [hr]
    exact positiveTerminal_restrict_all Q
  · have c := zCard_union (disjoint_sdiff_left : Disjoint (H\F) F)
    rw [sdiff_union_of_subset hfH] at c
    have r := tight_terminalDeficit M hfH (Subset.rfl : H\F⊆H\F)
    rw [sdiff_union_of_subset hfH] at r
    omega

#print axioms positiveRayAnchor_valid
end KiwiLean.Speyer.Structure.Cells
