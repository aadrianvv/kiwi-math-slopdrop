module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderReceiverGroup
public import KiwiLean.SpeyerP2bcSupport.P2bReceiverAllocation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem terminalPart_inter_card_sum (M : Matroid E) (s : Finset (TerminalIdx M)) (I : Set E) :
    zCard (I∩terminalPart M s)=∑ j∈s,zCard (I∩terminalBlock M j) := by
  induction s using Finset.induction_on with
  | empty => have r : terminalPart M ∅=∅ := by ext x; simp [terminalPart]
             simp [r,zCard]
  | insert j s hj ih =>
    rw [terminalPart_insert,Finset.sum_insert hj,inter_union_distrib_left,zCard_union
      ((terminalPart_disjoint_insert M j s hj).mono inter_subset_right inter_subset_right),ih]

theorem sum_packedDeficit_receiver_grounds (M : Matroid E) {L I J : Set E}
    (hL : L⊆M.E) (hi : M.IsBase I) (hj : M.IsBase J) :
    let _ := Fintype.ofFinite (TerminalIdx (M ／ L))
    (∑ q : TerminalIdx (M ／ L), packedCutWeight M I J (senderReceiverGround M L q)) =
      packedCutWeight M I J L := by
  intro inst
  let : Fintype (TerminalIdx (M ／ L)) := inst
  let Q := M ／ L
  let b := terminalBlock Q
  let r (q : TerminalIdx Q) := zRank Q (b q)
  have bg (q : TerminalIdx Q) : b q⊆M.E := fun i hi=>(hi.choose).1
  have K (q : TerminalIdx Q) :
      zRank M (M.E\b q)=zRank M M.E-r q := by
    let H := senderReceiverGround M L q
    have Hs : H⊆M.E := sdiff_subset
    have E₀ : M.E\H=b q := by
      change M.E\(M.E\b q)=b q
      rw [Set.sdiff_sdiff_right_self,inter_eq_right.mpr (bg q)]
    have h := zRank_contract_add M Hs (Subset.rfl : M.E\H⊆M.E\H)
    rw [sdiff_union_of_subset Hs,E₀] at h
    have eq := (senderReceiverGround_restrict_terminal M hL q).2.1
    change M ／ H=Q ↾ b q at eq
    rw [eq] at h
    have eq' : zRank (Q ↾ b q) (b q)=r q := by simp only [r,zRank,Q.restrict_eRk_eq Subset.rfl]
    rw [eq'] at h
    change zRank M H=_
    omega
  have tr : (∑ q,r q)=zRank M M.E-zRank M L := by
    have H := (terminal_parts_rank_card_sum Q Finset.univ).1
    rw [terminalPart_univ] at H
    have K := zRank_contract_add M hL (Subset.rfl : M.E\L⊆M.E\L)
    rw [sdiff_union_of_subset hL] at K
    change zRank Q Q.E+zRank M L=zRank M M.E at K
    change _ = ∑ q,r q at H
    omega
  have ti (U : Set E) (hu : M.IsBase U) : (∑ q,zCard (U∩b q))=zCard U-zCard (U∩L) := by
    have H := terminalPart_inter_card_sum Q Finset.univ U
    rw [terminalPart_univ] at H
    have Qg : Q.E=M.E\L := contract_ground _ _
    have E' : U∩Q.E=U\L := by
      rw [Qg]
      ext i
      have P : i∈U → i∈M.E := fun h=>hu.subset_ground h
      simp only [mem_sdiff,mem_inter_iff]
      tauto
    rw [E'] at H
    have H' := zCard_union (disjoint_sdiff_right.mono_left inter_subset_right : Disjoint (U∩L) (U\L))
    rw [inter_union_sdiff] at H'
    exact H.symm.trans (by omega)
  have A := receiver_basis_deficit_allocation M hi b r bg K tr (ti _ hi)
  have B := receiver_basis_deficit_allocation M hj b r bg K tr (ti _ hj)
  have W (X : Set E) : packedCutWeight M I J X =
      (zRank M X-zCard (I∩X))+(zRank M X-zCard (J∩X)) := by unfold packedCutWeight; ring
  simp only [W,Finset.sum_add_distrib,senderReceiverGround]
  rw [A,B]

theorem occupied_tightReceiverWeight_eq_packed (M : Matroid E) {I J B H : Set E}
    (hd : Disjoint I J) (hh : H⊆M.E) (h : tightOccupation M B H ∅=1) :
    tightReceiverWeight M B H (M.E\(I∪J)) = packedCutWeight M I J H := by
  have h0 : ∀ X,TightFullLoss M B H X→H⊆X := by
    intro X hx
    unfold tightOccupation at h
    split_ifs at h with H
    · exact H X hx (empty_subset _)
    · norm_num at h
  have h1 (i : E) : tightOccupation M B H {i}=1 :=
    ite_eq_left (fun X hx _=>h0 X hx)
  rw [tightReceiverWeight,h,mul_one,packedCutWeight_deficit_and_residual M hd H hh]
  simp only [h1,Finset.sum_const,nsmul_eq_mul,mul_one,Int.cast_add,zCard_ncard]
  rw [Set.ncard_eq_toFinset_card (M.E\(I∪J)∩H) (Set.toFinite _)]
  simp [rankDeficit,zCard_ncard]

noncomputable def senderAllocation (M : Matroid E) (I J L : Set E) (q : TerminalIdx (M ／ L)) : ℝ :=
  if tightOccupation M (M.E\L) L ∅=1 then packedCutWeight M I J (senderReceiverGround M L q)
  else tightReceiverWeight M (M.E\L) L (M.E\(I∪J)) / circuitComponentCount (M ／ L)

theorem senderAllocation_sum (M : Matroid E) {I J L : Set E}
    (hi : M.IsBase I) (hj : M.IsBase J) (hd : Disjoint I J) (hL : PositiveRayGroup M L) :
    let _ := Fintype.ofFinite (TerminalIdx (M ／ L))
    (∑ q : TerminalIdx (M ／ L),senderAllocation M I J L q) =
      tightReceiverWeight M (M.E\L) L (M.E\(I∪J)) := by
  intro inst
  let : Fintype (TerminalIdx (M ／ L)) := inst
  let Q := M ／ L
  have nn : Nonempty (TerminalIdx Q) := by
    obtain ⟨i,hi,hn⟩ := Set.exists_of_ssubset hL.2.1
    exact ⟨Quotient.mk _ ⟨i,hi,hn⟩⟩
  have count : (0:ℝ)<circuitComponentCount Q := by
    rw [circuitComponentCount,Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos
  by_cases h : tightOccupation M (M.E\L) L ∅=1
  · simp only [senderAllocation,h,ite_true]
    rw [occupied_tightReceiverWeight_eq_packed M hd hL.2.1.subset h]
    exact_mod_cast sum_packedDeficit_receiver_grounds M hL.2.1.subset hi hj
  · simp only [senderAllocation,h,ite_false,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change (Fintype.card (TerminalIdx Q):ℝ)*(_/circuitComponentCount Q)=_
    have e : Fintype.card (TerminalIdx Q)=circuitComponentCount Q :=
      Nat.card_eq_fintype_card.symm
    rw [e]
    field_simp [count.ne']

#print axioms senderAllocation_sum
end KiwiLean.Speyer.Structure.Cells
