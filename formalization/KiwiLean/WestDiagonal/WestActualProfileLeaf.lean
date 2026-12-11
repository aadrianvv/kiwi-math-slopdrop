import KiwiLean.WestDiagonal.WestActualLeafMatch
import KiwiLean.WestDiagonal.WestActualWitnessSetup

namespace KiwiLean.Wave56_7

theorem westActualProfile_eq (gs : List (List Nat)) :
    westActualProfile gs = westCompleteGapState (gs.map List.length) := by
  unfold westActualProfile westCompleteGapState
  congr 1
  funext j
  rw [List.getElem?_map]
  cases gs[j.val]? <;> rfl

theorem westActualProfile_replicate_refines (gs : List (List Nat)) :
    ProfileRefines (Array.replicate 9 none) (westActualProfile gs) := by
  intro i k h
  by_cases H : i<9 <;> simp [H] at h

theorem westActualProfile_leaf {o : List Nat} (gs : List (List Nat))
    (hG : profileBad o (westActualProfile gs) = .ok true) :
    ∃! q : Array (Option Nat), q∈profileLeafStates o (Array.replicate 9 none) 10 ∧
      ProfileRefines q (westActualProfile gs) := by
  refine profileLeafStates_unique (by simp) (by simp [westActualProfile]) ?_
    (westActualProfile_replicate_refines gs) hG ?_
  · intro j k h
    by_cases hj : j<9
    · rw [westActualProfile_lookup gs hj] at h
      have E := Option.some.inj h
      omega
    · simp [westActualProfile,hj] at h
  · have H := Finset.card_filter_le (s:=Finset.range 9)
          (p:=fun j => (Array.replicate 9 (none : Option Nat))[j]?.join=none)
    simpa [profileRemaining] using Nat.lt_succ_of_le H

#print axioms westActualProfile_leaf
end KiwiLean.Wave56_7
