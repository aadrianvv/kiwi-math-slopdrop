import KiwiLean.S0047.FiniteSevenReduction
import KiwiLean.S0047.FiniteSevenCuts5
import KiwiLean.S0047.FiniteSevenCuts6
import KiwiLean.S0047.FiniteSevenCuts7
import KiwiLean.S0047.FiniteSevenCuts8
import KiwiLean.S0047.FiniteSevenCuts9
import KiwiLean.S0047.FiniteSevenCuts10
import KiwiLean.S0047.FiniteSevenCuts11
import KiwiLean.S0047.FiniteSevenCuts12
import KiwiLean.S0047.FiniteSevenCuts13

/-! Degree thirty from the preceding staircase and the certified
one-column cuts or rank inequalities for every narrow target. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl YoungDiagram Shape
set_option maxHeartbeats 1500000

theorem covered : Covered := by
  intro x y lo hi le gap
  rcases (by omega : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=4 ∨ y=5) with rfl|rfl
    · exact ⟨_,ok504⟩
    exact ⟨_,ok505⟩
  · rcases (by omega : y=5 ∨ y=6) with rfl|rfl
    · exact ⟨_,ok605⟩
    exact ⟨_,ok606⟩
  · rcases (by omega : y=6 ∨ y=7) with rfl|rfl
    · exact ⟨_,ok706⟩
    exact ⟨_,ok707⟩
  · rcases (by omega : y=7 ∨ y=8) with rfl|rfl
    · exact ⟨_,ok807⟩
    exact ⟨_,ok808⟩
  · rcases (by omega : y=8 ∨ y=9) with rfl|rfl
    · exact ⟨_,ok908⟩
    exact ⟨_,ok909⟩
  · rcases (by omega : y=9 ∨ y=10) with rfl|rfl
    · exact ⟨_,ok1009⟩
    exact ⟨_,ok1010⟩
  · rcases (by omega : y=10 ∨ y=11) with rfl|rfl
    · exact ⟨_,ok1110⟩
    exact ⟨_,ok1111⟩
  · rcases (by omega : y=11 ∨ y=12) with rfl|rfl
    · exact ⟨_,ok1211⟩
    exact ⟨_,ok1212⟩
  · rcases (by omega : y=12 ∨ y=13) with rfl|rfl
    · exact ⟨_,ok1312⟩
    exact ⟨_,ok1313⟩

theorem degree_30_optimal (a : Tableau 30 (finiteSource 20)) : OptimalSplitSource a :=
  optimal_of_covered covered a

#print axioms degree_30_optimal
end
end KiwiLean.S0047.FiniteCore.Seven
