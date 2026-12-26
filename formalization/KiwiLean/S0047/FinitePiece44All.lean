import KiwiLean.S0047.FinitePiece44LibValid
import KiwiLean.S0047.FinitePiece44Batch5x5
import KiwiLean.S0047.FinitePiece44Batch6x5
import KiwiLean.S0047.FinitePiece44Batch6x6
import KiwiLean.S0047.FinitePiece44Batch7x6
import KiwiLean.S0047.FinitePiece44Batch7x7
import KiwiLean.S0047.FinitePiece44Batch8x7
import KiwiLean.S0047.FinitePiece44Batch8x8
import KiwiLean.S0047.FinitePiece44Batch9x8
import KiwiLean.S0047.FinitePiece44Batch9x9
import KiwiLean.S0047.FinitePiece44Batch10x9
import KiwiLean.S0047.FinitePiece44Batch10x10
import KiwiLean.S0047.FinitePiece44Batch11x10
import KiwiLean.S0047.FinitePiece44Batch11x11
import KiwiLean.S0047.FinitePiece44Batch12x11
import KiwiLean.S0047.FinitePiece44Batch12x12

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem covered : Covered := by
  intro x y lo hi le gap
  rcases (by omega : x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases (by omega : y=4 ∨ y=5) with rfl|rfl
    · exact ⟨[],by decide +kernel⟩
    · exact ⟨_,plans5x5_pass⟩
  · rcases (by omega : y=5 ∨ y=6) with rfl|rfl
    · exact ⟨_,plans6x5_pass⟩
    · exact ⟨_,plans6x6_pass⟩
  · rcases (by omega : y=6 ∨ y=7) with rfl|rfl
    · exact ⟨_,plans7x6_pass⟩
    · exact ⟨_,plans7x7_pass⟩
  · rcases (by omega : y=7 ∨ y=8) with rfl|rfl
    · exact ⟨_,plans8x7_pass⟩
    · exact ⟨_,plans8x8_pass⟩
  · rcases (by omega : y=8 ∨ y=9) with rfl|rfl
    · exact ⟨_,plans9x8_pass⟩
    · exact ⟨_,plans9x9_pass⟩
  · rcases (by omega : y=9 ∨ y=10) with rfl|rfl
    · exact ⟨_,plans10x9_pass⟩
    · exact ⟨_,plans10x10_pass⟩
  · rcases (by omega : y=10 ∨ y=11) with rfl|rfl
    · exact ⟨_,plans11x10_pass⟩
    · exact ⟨_,plans11x11_pass⟩
  · rcases (by omega : y=11 ∨ y=12) with rfl|rfl
    · exact ⟨_,plans12x11_pass⟩
    · exact ⟨_,plans12x12_pass⟩

theorem low_heights {μ : YoungDiagram} (area : μ.card = 44) (height : 7 ≤ μ.colLen 0)
    (low : μ.colLen 0 ≤ 10) (wide : 5 ≤ μ.rowLen 0)
    (thin : μ.rowLen 0 ≤ μ.rowLen 1+1) (mid : μ.rowLen 1 ≤ μ.rowLen 2+3)
    (lo : μ.rowLen 2 ≤ μ.rowLen 3+1) :
    Both (finiteSource 34) μ :=
  small library_ok covered area height low wide thin mid lo

#print axioms low_heights
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
