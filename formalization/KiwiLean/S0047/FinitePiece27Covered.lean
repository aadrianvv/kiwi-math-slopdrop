import KiwiLean.S0047.FinitePiece27Reduction
import KiwiLean.S0047.FinitePiece27Block2
import KiwiLean.S0047.FinitePiece27Block6

namespace KiwiLean.S0047.FiniteCore.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem covered : Covered := by
  intro x y lo hi le pos gap
  rcases (by omega : x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=1 ∨ y=2) with rfl|rfl
    · exact ⟨_,band_ok201⟩
    · exact ⟨_,band_ok202⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3) with rfl|rfl|rfl
    · exact ⟨_,band_ok301⟩
    · exact ⟨_,band_ok302⟩
    · exact ⟨_,band_ok303⟩
  · rcases (by omega : y=1 ∨ y=2 ∨ y=3 ∨ y=4) with rfl|rfl|rfl|rfl
    · exact ⟨_,band_ok401⟩
    · exact ⟨_,band_ok402⟩
    · exact ⟨_,band_ok403⟩
    · exact ⟨_,band_ok404⟩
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

#print axioms covered
end
end KiwiLean.S0047.FiniteCore.TwentySeven
