module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderSumAssemble

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

abbrev ReceiverFiber (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (H : ReceiverFlat M) (j : (receiverDataFor M hn H).Cell) :=
  {F : {G : Set H.val // (receiverDataFor M hn H).C G} // receiverActive M hm hn ⟨H,j,F⟩}

def receiverFiberEquiv (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) :
    ReceiverActive M hm hn ≃ Σ H : ReceiverFlat M,
      Σ j : (receiverDataFor M hn H).Cell, ReceiverFiber M hm hn H j where
  toFun r := ⟨r.val.1,r.val.2.1,⟨r.val.2.2,r.property⟩⟩
  invFun r := ⟨⟨r.1,r.2.1,r.2.2.val⟩,r.2.2.property⟩
  left_inv := by rintro ⟨⟨H,j,F⟩,h⟩; rfl
  right_inv := by rintro ⟨H,j,F,h⟩; rfl

theorem receiver_fiber_nonnegative (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) {I J : Set E} (hi : M.IsBase I) (hj : M.IsBase J)
    (hd : Disjoint I J) (H : ReceiverFlat M) (j : (receiverDataFor M hn H).Cell) :
    let _ := Fintype.ofFinite (ReceiverFiber M hm hn H j)
    0 ≤ ∑ F : ReceiverFiber M hm hn H j, receiverSummand M hm hn I J ⟨H,j,F.val⟩ := by
  intro inst
  let : Fintype (ReceiverFiber M hm hn H j) := inst
  let D := receiverDataFor M hn H
  let Q := (D.model hm).model j
  by_cases hnz : Cells.rankTop Q≠0
  swap
  · rw [Finset.sum_eq_zero (fun F _=> (hnz F.property.1).elim)]
  have cleanT : cleanGround (freeMarked D.N) := by
    apply freeMarked_clean_of_loopless D.N D.ground D.nonloop
    obtain ⟨x,hx⟩ := D.good.1
    let i : H.val := ⟨x,hx⟩
    have e : zRank D.N ({i} : Set H.val)=1 := by simp [zRank,(D.nonloop i).eRk_eq]
    have k := zRank_mono D.N (subset_univ ({i} : Set H.val))
    rw [e] at k
    omega
  obtain ⟨G,_,hle,T,tg,d,hq⟩ := receiver_canonical_exterior D.N D.C D.cut D.all (D.model hm) j cleanT
  let L := Q ↾ markedOldSet G.val
  let R := T.comap (oldEmbed : H.val ↪ Option H.val)
  have hr : T.E⊆range (oldEmbed : H.val ↪ Option H.val) := by
    rw [tg,marked_old_complement_image]
    exact image_subset_range _ _
  let : Fintype (TerminalIdx R) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := receiverMarkedAppendable_positive_boolean D.N D.C D.cut D.ground D.all
    (D.model hm) j L T d hq hr cleanT
  change Finset (TerminalIdx R) at s
  have sat (F : ReceiverFiber M hm hn H j) : alwaysSaturated R (F.val.val)ᶜ :=
    receiver_canonical_exterior_saturated D.N D.C D.cut D.all (D.model hm) j G hle T tg d hq
      F.val F.property.2.1.1
  let toPart (F : ReceiverFiber M hm hn H j) :=
    Classical.choose (saturated_finset_blocks R (sat F))
  have toPart_spec (F : ReceiverFiber M hm hn H j) :
      terminalPart R (toPart F)=(F.val.val)ᶜ :=
    (Classical.choose_spec (saturated_finset_blocks R (sat F))).1
  let occupied : Bool := decide (tightOccupation M (M.E \ H.val) H.val ∅=1)
  let w := Cells.rankTop (M ／ H.val)*Cells.rankTop Q*receiverBaseWeight M I J H.val
  have eq :
      (∑ F : ReceiverFiber M hm hn H j, receiverSummand M hm hn I J ⟨H,j,F.val⟩) =
        ∑ t∈s.powerset,w*((-1:ℝ)^t.card/(if occupied then 1 else (t.card+1:ℝ))) := by
    apply Finset.sum_bij (fun F _=>toPart F)
    · intro F _
      apply Finset.mem_powerset.mpr
      exact (hs _).mp ⟨F.val,by rw [toPart_spec,compl_compl],F.property.2⟩
    · intro F _ G _ he
      have e := (toPart_spec F).symm.trans ((congrArg (terminalPart R) he).trans (toPart_spec G))
      exact Subtype.ext (Subtype.ext (compl_injective e))
    · intro t ht
      obtain ⟨F,hF,h⟩ := (hs t).mpr (Finset.mem_powerset.mp ht)
      let f : ReceiverFiber M hm hn H j := ⟨F,hnz,h⟩
      have E : terminalPart R t=(f.val.val)ᶜ := by
        change terminalPart R t=(F.val)ᶜ
        rw [hF,compl_compl]
      exact ⟨f,Finset.mem_univ _,((Classical.choose_spec (saturated_finset_blocks R (sat f))).2 t E).symm⟩
    · intro F _
      have e := receiverMarkedAppendable_contract_eq_exterior D.N D.C D.cut D.ground D.all
        (D.model hm) j L T d hq hr F.val (sat F) F.property.2.1
      change D.N ／ F.val.val=R ↾ (F.val.val)ᶜ at e
      rw [←toPart_spec F] at e
      have count : circuitComponentCount (D.N ／ F.val.val)=(toPart F).card := by
        rw [e,terminalPart_component_count]
      change w*((-1:ℝ)^(circuitComponentCount (D.N ／ F.val.val))/_)=_
      simp [count,occupied]
  rw [eq]
  exact receiver_boolean_weights_nonnegative s occupied w
    (mul_nonneg (mul_nonneg (rankTop_nonneg _) (rankTop_nonneg _))
      (receiverBaseWeight_nonneg M hi hj hd D.good.2.1.subset))

theorem receivers_global_nonnegative (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) {I J : Set E} (hi : M.IsBase I) (hj : M.IsBase J)
    (hd : Disjoint I J) :
    let _ := Fintype.ofFinite (ReceiverActive M hm hn)
    0 ≤ ∑ r : ReceiverActive M hm hn, receiverSummand M hm hn I J r.val := by
  intro inst
  let : Fintype (ReceiverActive M hm hn) := inst
  let : Fintype (ReceiverFlat M) := Fintype.ofFinite _
  let : (H : ReceiverFlat M)→Fintype ((receiverDataFor M hn H).Cell) := fun _=>Fintype.ofFinite _
  let : (H : ReceiverFlat M)→(j : (receiverDataFor M hn H).Cell)→Fintype (ReceiverFiber M hm hn H j) :=
    fun _ _=>Fintype.ofFinite _
  let f (r : Σ H : ReceiverFlat M, Σ j : (receiverDataFor M hn H).Cell,ReceiverFiber M hm hn H j) :=
    receiverSummand M hm hn I J ⟨r.1,r.2.1,r.2.2.val⟩
  rw [Fintype.sum_equiv (receiverFiberEquiv M hm hn) (fun r=>receiverSummand M hm hn I J r.val) f (fun _=>rfl),Fintype.sum_sigma]
  apply Finset.sum_nonneg
  intro H _
  rw [Fintype.sum_sigma]
  exact Finset.sum_nonneg (fun j _=>receiver_fiber_nonnegative M hm hn hi hj hd H j)

#print axioms receiver_fiber_nonnegative
#print axioms receivers_global_nonnegative
end KiwiLean.Speyer.Structure.Penultimate
