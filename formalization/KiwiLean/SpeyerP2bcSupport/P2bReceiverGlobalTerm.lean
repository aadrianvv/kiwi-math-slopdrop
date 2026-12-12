module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderReceiverCorrespondence
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverAllocation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

noncomputable def senderSummand (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (I J : Set E) (x : SenderRaw M hm hn) : ℝ :=
  Cells.rankTop ((senderPackageFor M hm hn x.1).model x.2)*
    (-signedRankTop (M ／ x.1.1.val))*senderAllocation M I J x.1.1.val x.1.2

noncomputable def receiverBaseWeight (M : Matroid E) (I J H : Set E) : ℝ :=
  if tightOccupation M (M.E \ H) H ∅=1 then packedCutWeight M I J H
  else tightReceiverWeight M (M.E \ H) H (M.E \ (I∪J))

noncomputable def receiverSummand (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (I J : Set E) (r : ReceiverRaw M hn) : ℝ :=
  let H := r.1.val
  let D := receiverDataFor M hn r.1
  let k := circuitComponentCount (D.N ／ r.2.2.val)
  (Cells.rankTop (M ／ H)*Cells.rankTop ((D.model hm).model r.2.1)*receiverBaseWeight M I J H)*
    ((-1:ℝ)^k/(if tightOccupation M (M.E \ H) H ∅=1 then 1 else (k+1:ℝ)))

theorem receiverBaseWeight_nonneg (M : Matroid E) {I J H : Set E} (hi : M.IsBase I)
    (hj : M.IsBase J) (hd : Disjoint I J) (hH : H⊆M.E) :
    0 ≤ receiverBaseWeight M I J H := by
  unfold receiverBaseWeight
  split
  · exact_mod_cast packedCutWeight_nonnegative M hi hj H
  · exact tightReceiverWeight_nonneg_of_basis_pair M hi hj hd hH

theorem senderReceiver_reserve_of_cell (M : Matroid E) (hm : CircuitConnected M)
    {H : Set E} (D : ReceiverData M H) (j : D.Cell)
    (hx : Cells.rankTop ((D.model hm).model j)≠0) : intrinsicReserve (M ↾ H)≠0 := by
  have eq := receiverSubdivision_sum_reserve M hm H D.good.2.1 D.hn D.good.1
  dsimp only at eq
  rw [eq]
  let : Fintype D.Cell := Fintype.ofFinite _
  have Pos : 0 < Cells.rankTop ((D.model hm).model j) := lt_of_le_of_ne (rankTop_nonneg _) hx.symm
  have K := Finset.single_le_sum (f:=fun i : D.Cell=>Cells.rankTop ((D.model hm).model i))
    (fun i _=>rankTop_nonneg _) (Finset.mem_univ j)
  exact (Pos.trans_le K).ne'

theorem senderReceiverTerm_eq (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (I J : Set E) {x : SenderActive M hm hn} {r : ReceiverActive M hm hn}
    (h : SenderReceiverLink M hm hn x r) :
    senderSummand M hm hn I J x.val=receiverSummand M hm hn I J r.val := by
  obtain ⟨j,hj,he⟩ := h
  have hr := r.property
  change receiverActive M hm hn r.val at hr
  rw [hj] at hr ⊢
  let H := senderReceiverFlat M x.val.1
  let D := receiverDataFor M hn H
  let F' := senderReceiverLabel M hn x.val.1
  let X := x.val.1.1.val
  let q := x.val.1.2
  let P := senderPackageFor M hm hn x.val.1
  let L := (M ↾ H.val) ／ X
  let S := M ／ H.val
  let k := circuitComponentCount (D.N ／ F'.val)
  let A := Cells.rankTop (P.model x.val.2)
  have hX := x.val.1.1.property
  have loss : FullLoss M (M.E \ H.val) H.val X := senderReceiver_fullLoss' M hX.2.1.subset q
  have Hres := senderReceiver_reserve_of_cell M hm D j hr.1
  have K := senderReceiver_occupation_and_weight M hm hn hX q Hres (M.E \ (I∪J))
  have eO : tightOccupation M (M.E \ H.val) H.val ∅=tightOccupation M (M.E \ X) X ∅ :=
    K.1 ∅ (empty_subset _)
  have lc := senderReceiver_terminal_clean M hX q
  have ec : Cells.rankTop (D.N ／ F'.val)=Cells.rankTop L :=
    sender_receiver_local_contraction_weight M loss.1 D.good.2.1.subset lc
  have hc := receiverMarkedAppendable_clean_contraction D.N D.C D.cut D.ground D.all
    (D.model hm) j F' hr.2.1
  change (D.model hm).model j=senderLiftMatroid D.N (P.model x.val.2) (P.ground x.val.2) D.ground at he
  have ewt := sender_lift_weight D.N D.ground (P.model x.val.2) (P.ground x.val.2) (P.clean x.val.2)
    hc (he ▸ (D.model hm).clean j)
  rw [←he] at ewt
  change Cells.rankTop ((D.model hm).model j)=A*Cells.rankTop (D.N ／ F'.val) at ewt
  rw [ec] at ewt
  have hk : circuitComponentCount (M ／ X)=k+1 := by
    rw [receiver_fullLoss_count M D.good loss]
    exact congrArg (· + 1) (receiver_local_contraction_count M loss.1 D.good.2.1.subset).symm
  have decomp := fullLoss_balanced_factor_zRank M loss disjoint_sdiff_right
    (by rw [union_comm,sdiff_union_of_subset D.good.2.1.subset])
  dsimp only at decomp
  have dis : Disjoint L.E S.E := by rw [contract_ground,restrict_ground_eq,contract_ground]
                                    exact disjoint_sdiff_right.mono_left sdiff_subset
  change M ／ X=L.disjointSum S dis at decomp
  have hwt : Cells.rankTop (M ／ X)=Cells.rankTop L*Cells.rankTop S := by
    have clean := clean_of_rankTop_nonzero' _ hX.2.2.2.2.1
    conv_lhs => rw [decomp]
    exact rankTop_disjointSum_clean_allow_empty L S dis (decomp ▸ clean)
  change A*(-signedRankTop (M ／ X))*senderAllocation M I J X q =
    (Cells.rankTop S*Cells.rankTop ((D.model hm).model j)*receiverBaseWeight M I J H.val)*
      ((-1:ℝ)^k/(if tightOccupation M (M.E \ H.val) H.val ∅=1 then 1 else (k+1:ℝ)))
  rw [signedRankTop,hwt,ewt,hk,pow_succ]
  unfold senderAllocation receiverBaseWeight
  have g : senderReceiverGround M X q=H.val := rfl
  rw [g,←eO]
  by_cases ho : tightOccupation M (M.E \ H.val) H.val ∅=1
  · simp only [ho,ite_true,div_one]
    ring
  · have h0 : tightOccupation M (M.E \ X) X ∅=0 := by
      unfold tightOccupation at *
      split at * <;> simp_all
    have et := K.2 h0
    change tightReceiverWeight M (M.E \ H.val) H.val _=tightReceiverWeight M (M.E \ X) X _ at et
    rw [ite_eq_right ho,ite_eq_right ho,ite_eq_right ho,←et,hk,Nat.cast_add,Nat.cast_one]
    ring

#print axioms senderReceiverTerm_eq
end KiwiLean.Speyer.Structure.Penultimate
