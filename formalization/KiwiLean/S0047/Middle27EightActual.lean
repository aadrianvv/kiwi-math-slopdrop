import KiwiLean.S0047.Middle27CompactJoin00
import KiwiLean.S0047.Middle27CompactJoin01
import KiwiLean.S0047.Middle27SlimColumns
import KiwiLean.S0047.Middle27CompactRect21

namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Pieces.TwentySeven
def firstEightColumns : List (List ℕ) := [[7, 7, 7, 4, 1, 1], [9, 5, 4, 4, 4, 1], [7, 5, 5, 4, 4, 2], [7, 5, 5, 4, 2, 2, 2], [7, 7, 7, 6], [8, 5, 5, 4, 4, 1], [7, 7, 6, 3, 2, 2], [7, 7, 5, 4, 2, 2]]

theorem first_eight_in_scope : firstEightColumns.length = 8 ∧ firstEightColumns.Nodup ∧ ∀ z∈firstEightColumns,z∈closeColumns := by
  decide +kernel

/-- This unconditional early block uses the exact S21 rectangular donor. -/
theorem first_eight_actual : ∀ c ∈ firstEightColumns, Both (finiteSource 17) (columnShape c) := by
  rw [←source_as_rows 17]
  simp only [firstEightColumns,List.forall_mem_cons]
  exact ⟨compact11,compact17,compact32,compact38,compact0 Middle21Rectangle.rectangle,compact20,compact23,compact24,by simp⟩

#print axioms first_eight_in_scope
#print axioms first_eight_actual
end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
