module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverGlobalTerm

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

theorem finite_sum_if_eq_subtype {A : Type*} [Fintype A] (p : A→Prop)
    (f : A→ℝ) [Fintype (Subtype p)] :
    (∑ a, if p a then f a else 0) = ∑ a : Subtype p, f a.val := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {E : Type} [Fintype E]

theorem sender_global_sum (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) {I J : Set E} (hi : M.IsBase I) (hj : M.IsBase J) (hd : Disjoint I J) :
    let _ := Fintype.ofFinite (Set E)
    let _ := Fintype.ofFinite (SenderActive M hm hn)
    (∑ H : Set E, if PositiveRayGroup M H then
        intrinsicReserve (M ↾ H)*(-signedRankTop (M ／ H))*
          tightReceiverWeight M (M.E \ H) H (M.E \ (I∪J)) else 0) =
      ∑ x : SenderActive M hm hn, senderSummand M hm hn I J x.val := by
  intro inst instA
  let : Fintype (Set E) := inst
  let : Fintype (SenderActive M hm hn) := instA
  let : Fintype (SenderFlat M) := Fintype.ofFinite _
  let fQ (L : SenderFlat M) : Fintype (TerminalIdx (M ／ L.val)) := Fintype.ofFinite _
  let fI (s : SenderOwner M) : Fintype (SenderCellOf M hm hn s) := Fintype.ofFinite _
  let : (L : SenderFlat M)→Fintype (TerminalIdx (M ／ L.val)) := fQ
  let : (s : SenderOwner M)→Fintype (SenderCellOf M hm hn s) := fI
  let w := senderSummand M hm hn I J
  have E1 (L : SenderFlat M) :
      intrinsicReserve (M ↾ L.val)*(-signedRankTop (M ／ L.val))*
        tightReceiverWeight M (M.E \ L.val) L.val (M.E \ (I∪J)) =
        ∑ q : TerminalIdx (M ／ L.val),∑ i : SenderCellOf M hm hn ⟨L,q⟩, w ⟨⟨L,q⟩,i⟩ := by
    let A (q : TerminalIdx (M ／ L.val)) :=
      ∑ i : SenderCellOf M hm hn ⟨L,q⟩, Cells.rankTop ((senderPackage M hm hn L.property q).model i)
    have hA (q : TerminalIdx (M ／ L.val)) : A q=intrinsicReserve (M ↾ L.val) :=
      senderPackage_sum M hm hn L.property q
    rw [positiveGroup_sum_expand M hi hj hd L.property A hA]
    apply Finset.sum_congr rfl
    intro q _
    unfold A
    rw [Finset.sum_mul,Finset.sum_mul]
    rfl
  rw [finite_sum_if_eq_subtype]
  simp_rw [E1]
  change (∑ L : SenderFlat M,∑ q : TerminalIdx (M ／ L.val),∑ i : SenderCellOf M hm hn ⟨L,q⟩, w ⟨⟨L,q⟩,i⟩)=_
  rw [←Fintype.sum_sigma (fun s : SenderOwner M=>∑ i : SenderCellOf M hm hn s,w ⟨s,i⟩)]
  rw [←Fintype.sum_sigma w,←finite_sum_if_eq_subtype (senderActive M hm hn) w]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : senderActive M hm hn x
  · rw [ite_eq_left hx]
  · have eq : Cells.rankTop ((senderPackageFor M hm hn x.1).model x.2)=0 := not_ne_iff.mp hx
    rw [ite_eq_right hx]
    simp [w,senderSummand,eq]

theorem sender_receiver_global_eq (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (I J : Set E) :
    let _ := Fintype.ofFinite (SenderActive M hm hn)
    let _ := Fintype.ofFinite (ReceiverActive M hm hn)
    (∑ x : SenderActive M hm hn, senderSummand M hm hn I J x.val) =
      ∑ r : ReceiverActive M hm hn, receiverSummand M hm hn I J r.val := by
  intro instS instR
  let : Fintype (SenderActive M hm hn) := instS
  let : Fintype (ReceiverActive M hm hn) := instR
  exact Fintype.sum_equiv (senderReceiverEquiv M hm hn) _ _ (fun x=>
    senderReceiverTerm_eq M hm hn I J (senderReceiverEquiv_link M hm hn x))

#print axioms sender_global_sum
#print axioms sender_receiver_global_eq
end KiwiLean.Speyer.Structure.Penultimate
