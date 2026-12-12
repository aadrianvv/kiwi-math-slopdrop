module

public import KiwiLean.SpeyerP2bcSupport.P2bOccupationTransport
public import KiwiLean.SpeyerP2bcSupport.P2bTightWeightNonneg

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open KiwiLean.Speyer.Structure.Cells (tightOccupation)
open scoped Classical BigOperators

variable {E : Type} [Finite E]

theorem receiver_weight_same_if_unoccupied (M : Matroid E) {B L D R : Set E}
    (hd : Disjoint L (B∪D)) (he : L∪(B∪D)=M.E)
    (transfer : ∀ T⊆L,tightOccupation M B (L∪D) T=tightOccupation M (B∪D) L T)
    (h : tightOccupation M (B∪D) L ∅=0) :
    Cells.tightReceiverWeight M B (L∪D) R = Cells.tightReceiverWeight M (B∪D) L R := by
  classical
  unfold Cells.tightReceiverWeight
  rw [transfer ∅ (empty_subset _),h,mul_zero,mul_zero,zero_add,zero_add]
  let X := (Set.toFinite (R∩L)).toFinset
  let Y := (Set.toFinite (R∩(L∪D))).toFinset
  change (∑ a∈Y,tightOccupation M B (L∪D) {a})=∑ a∈X,tightOccupation M (B∪D) L {a}
  have sub : X⊆Y := by
    intro i hi
    have H := (Set.Finite.mem_toFinset _).mp hi
    exact (Set.Finite.mem_toFinset _).mpr ⟨H.1,Or.inl H.2⟩
  rw [←Finset.sum_subset sub (f:=fun a=>tightOccupation M B (L∪D) {a})]
  · exact Finset.sum_congr rfl fun i hi=>transfer _ (singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mp hi).2)
  · intro i hi hn
    have H := (Set.Finite.mem_toFinset _).mp hi
    have K : i∉L := fun hL=>hn ((Set.Finite.mem_toFinset _).mpr ⟨H.1,hL⟩)
    exact receiver_outside_occupation_zero M hd he (singleton_subset_iff.mpr (H.2.resolve_left K)) h

#print axioms receiver_weight_same_if_unoccupied
end KiwiLean.Speyer.Structure.Penultimate
