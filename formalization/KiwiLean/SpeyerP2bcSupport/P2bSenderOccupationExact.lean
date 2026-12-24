module

public import KiwiLean.SpeyerP2bcSupport.P2bPositiveStrictExt

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem senderReceiver_occupation_and_weight (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) {L : Set E} (hL : PositiveRayGroup M L)
    (q : TerminalIdx (M ／ L)) (hR : intrinsicReserve (M ↾ senderReceiverGround M L q) ≠ 0) (R : Set E) :
    let H := senderReceiverGround M L q
    (∀ T⊆L,tightOccupation M (M.E\H) H T=tightOccupation M (M.E\L) L T) ∧
    (tightOccupation M (M.E\L) L ∅=0 →
      tightReceiverWeight M (M.E\H) H R=tightReceiverWeight M (M.E\L) L R) := by
  intro H
  let Q := M ／ L
  let B := terminalBlock Q q
  let D := H\L
  have bq : B⊆Q.E := fun i hi=>hi.choose
  have bg : B⊆M.E := bq.trans sdiff_subset
  have hB : B.Nonempty := terminalBlock_nonempty Q q
  have br : M.E\H=B := by
    change M.E\(M.E\B)=B
    rw [Set.sdiff_sdiff_right_self,inter_eq_right.mpr bg]
  have fa : H⊆M.E := sdiff_subset
  have Qp : rankTop Q ≠ 0 := hL.2.2.2.2.1
  have Qc : cleanGround Q := by
    by_contra hn
    have H' : Q.E≠∅ := (hB.mono bq).ne_empty
    apply Qp
    rw [rankTop,actualG,ite_eq_right H',ite_eq_right hn]
    simp
  obtain ⟨hl,_,_⟩ := senderReceiverGround_restrict_terminal M hL.2.1.subset q
  have lg : FullLoss M B H L := hl
  have lH : L⊆H := lg.1
  have hg : H∪B=M.E := sdiff_union_of_subset bg
  have hd : Disjoint H B := disjoint_sdiff_left
  have dD : Disjoint B D := hd.symm.mono_right sdiff_subset
  have hRe : L∪D=H := by rw [union_comm,sdiff_union_of_subset lH]
  have aa : B∪D=Q.E := by
    change B∪(H\L)=M.E\L
    rw [←hg,union_sdiff_distrib,sdiff_eq_left.mpr ((hd.mono_left lH).symm),union_comm]
  have HE : L∪(B∪D)=M.E := by rw [aa,contract_ground,union_comm,sdiff_union_of_subset hL.2.1.subset]
  have hDis : Disjoint L (B∪D) := aa.symm ▸ disjoint_sdiff_right
  have h0 : ¬FullLoss M B (L∪D) ∅ := by
    rw [hRe]
    exact fullLoss_empty_not_of_connected M hm hB (hL.1.mono lH) hd hg
  have hnR (X : Set E) (hX : X⊆M.E) :
      ∀ i∈(M ↾ X).E,(M ↾ X).IsNonloop i :=
    fun i hi=>restrict_isNonloop_iff.mpr ⟨hn _ (hX hi),hi⟩
  have deficit (U : Set E) (sU : U⊆M.E) (nU : U.Nonempty) (hP : intrinsicReserve (M ↾ U) ≠ 0) :
      rankDeficit M U ≤ 1 ∧ ∀ X⊆U,X.Nonempty → rankDeficit M U ≤ rankDeficit M X := by
    have C := intrinsicReserve_deficit_bounds (M ↾ U) nU (hnR U sU) hP
    have E' (X : Set E) (hx : X⊆U) : rankDeficit (M ↾ U) X=rankDeficit M X := by
      simp only [rankDeficit,zRank,M.restrict_eRk_eq hx]
    rw [restrict_ground_eq,E' U Subset.rfl] at C
    exact ⟨C.1,fun X hx ne=>E' X hx ▸ C.2 X hx ne⟩
  have dL := deficit L hL.2.1.subset hL.1 hL.2.2.2.1
  have dH := deficit H fa (hL.1.mono lH) hR
  let : Fintype (TerminalIdx Q) := Fintype.ofFinite _
  let s : Finset (TerminalIdx Q) := Finset.univ\{q}
  have single : terminalPart Q {q}=B := by
    change terminalPart Q {q}=terminalBlock Q q
    ext x; simp [terminalPart]
  have Dp : terminalPart Q s=D := by
    have e := terminalPart_partition Q ({q} : Finset (TerminalIdx Q))
    change terminalPart Q s=Q.E\terminalPart Q {q} at e
    rw [single,←aa] at e
    rwa [union_comm,union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp dD.symm).subset] at e
  have strict : ∀ X⊂D,rankDeficit (M ／ L) D < rankDeficit (M ／ L) X := by
    intro X hX
    have K := positive_terminalPart_strict_deficit Q Qc Qp hL.2.2.2.2.2 s (Dp.symm ▸ hX)
    rwa [Dp] at K
  have split : zRank Q (B∪D)=zRank Q B+zRank Q D := by
    rw [aa]
    have K := terminalPart_rank_add Q ({q} : Finset (TerminalIdx Q))
    have P := terminalPart_partition Q ({q} : Finset (TerminalIdx Q))
    change terminalPart Q s=Q.E\terminalPart Q {q} at P
    rw [Dp,single] at P
    rw [single,←P] at K
    exact K.symm
  have transfer (T : Set E) (hT : T⊆L) :
      tightOccupation M B (L∪D) T=tightOccupation M (B∪D) L T := by
    apply receiver_tight_occupation M hDis dD HE hL.1 (hRe.symm ▸ lg) h0 dL.1 hT dL.2 _ strict split
    rw [hRe]
    exact dH.2
  have qg : Q.E=M.E\L := contract_ground _ _
  have sB : B∪D=M.E\L := aa.trans qg
  refine ⟨fun T hT=>?_,fun h=>?_⟩
  · have K := transfer T hT
    rw [hRe,sB] at K
    simpa only [br] using K
  · have K := receiver_weight_same_if_unoccupied M hDis HE (R:=R) transfer
      (sB.symm ▸ h)
    rw [hRe,sB] at K
    simpa only [br] using K

#print axioms senderReceiver_occupation_and_weight
end KiwiLean.Speyer.Structure.Cells
