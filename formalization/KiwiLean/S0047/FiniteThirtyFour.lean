import KiwiLean.S0047.FiniteSevenThreeReduction
import KiwiLean.S0047.FinitePiece34All
import KiwiLean.S0047.FiniteSevenBlock5
import KiwiLean.S0047.FiniteSevenBlock6
import KiwiLean.S0047.FiniteSevenBlock7
import KiwiLean.S0047.FiniteSevenBlock8
import KiwiLean.S0047.FiniteSevenBlock9
import KiwiLean.S0047.FiniteSevenBlockUpper
import KiwiLean.S0047.FiniteSevenBlockFinal

/-! Each admissible leading pair at degree 34 has a verified tail list. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl YoungDiagram Shape
set_option maxHeartbeats 2500000

theorem covered_three : CoveredThree := by
  intro x y lo hi le pos gap
  rcases (by omega : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok501⟩
    · exact ⟨_,band_ok502⟩
    · exact ⟨_,band_ok503⟩
    · exact ⟨_,band_ok504⟩
    · exact ⟨_,band_ok505⟩
  · rcases (by omega : y=3 ∨ y=4 ∨ y=5 ∨ y=6) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok603⟩
    · exact ⟨_,band_ok604⟩
    · exact ⟨_,band_ok605⟩
    · exact ⟨_,band_ok606⟩
  · rcases (by omega : y=4 ∨ y=5 ∨ y=6 ∨ y=7) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok704⟩
    · exact ⟨_,band_ok705⟩
    · exact ⟨_,band_ok706⟩
    · exact ⟨_,band_ok707⟩
  · rcases (by omega : y=5 ∨ y=6 ∨ y=7 ∨ y=8) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok805⟩
    · exact ⟨_,band_ok806⟩
    · exact ⟨_,band_ok807⟩
    · exact ⟨_,band_ok808⟩
  · rcases (by omega : y=6 ∨ y=7 ∨ y=8 ∨ y=9) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok906⟩
    · exact ⟨_,band_ok907⟩
    · exact ⟨_,band_ok908⟩
    · exact ⟨_,band_ok909⟩
  · rcases (by omega : y=7 ∨ y=8 ∨ y=9 ∨ y=10) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1007⟩
    · exact ⟨_,band_ok1008⟩
    · exact ⟨_,band_ok1009⟩
    · exact ⟨_,band_ok1010⟩
  · rcases (by omega : y=8 ∨ y=9 ∨ y=10 ∨ y=11) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1108⟩
    · exact ⟨_,band_ok1109⟩
    · exact ⟨_,band_ok1110⟩
    · exact ⟨_,band_ok1111⟩
  · rcases (by omega : y=9 ∨ y=10 ∨ y=11 ∨ y=12) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1209⟩
    · exact ⟨_,band_ok1210⟩
    · exact ⟨_,band_ok1211⟩
    · exact ⟨_,band_ok1212⟩
  · rcases (by omega : y=10 ∨ y=11 ∨ y=12 ∨ y=13) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1310⟩
    · exact ⟨_,band_ok1311⟩
    · exact ⟨_,band_ok1312⟩
    · exact ⟨_,band_ok1313⟩
  · rcases (by omega : y=11 ∨ y=12 ∨ y=13 ∨ y=14) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1411⟩
    · exact ⟨_,band_ok1412⟩
    · exact ⟨_,band_ok1413⟩
    · exact ⟨_,band_ok1414⟩
  · rcases (by omega : y=12 ∨ y=13 ∨ y=14 ∨ y=15) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1512⟩
    · exact ⟨_,band_ok1513⟩
    · exact ⟨_,band_ok1514⟩
    · exact ⟨_,band_ok1515⟩
  · rcases (by omega : y=13 ∨ y=14 ∨ y=15 ∨ y=16) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok1613⟩
    · exact ⟨_,band_ok1614⟩
    · exact ⟨_,band_ok1615⟩
    · exact ⟨_,band_ok1616⟩

theorem degree_34_optimal (a : Tableau 34 (finiteSource 24)) : OptimalSplitSource a :=
  optimal_of_three covered_three Pieces.compact_support a

#print axioms degree_34_optimal
end
end KiwiLean.S0047.FiniteCore.Seven
