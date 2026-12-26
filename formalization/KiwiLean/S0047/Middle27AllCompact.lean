import KiwiLean.S0047.Middle27SlimJoin
import KiwiLean.S0047.Middle27SlimColumns
import KiwiLean.S0047.Middle27CompactRect21

namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Pieces.TwentySeven
set_option maxHeartbeats 1500000
theorem list_exact : closeColumns.length=39 ∧ closeColumns.Nodup ∧ ∀ c ∈ closeColumns, c.sum=27 ∧ ∀ x∈c, 0<x := by decide +kernel

/-- All 39 actual compact targets in the finite 27-box case, with no hypothesis
on any other representation or unproved donor. -/
theorem compact27_rows : ∀ c ∈ closeColumns, Both (rowsShape (finiteSourceRows 17)) (columnShape c) := by
  simp only [closeColumns,List.forall_mem_cons]
  exact ⟨compact0 Middle21Rectangle.rectangle,compact1,compact2,compact3,compact4,compact5,compact6,compact7,
    compact8,compact9,compact10,compact11,compact12,compact13,compact14,compact15,
    compact16,compact17,compact18,compact19,compact20,compact21,compact22,compact23,
    compact24,compact25,compact26,compact27,compact28,compact29,compact30,compact31,
    compact32,compact33,compact34,compact35,compact36,compact37,compact38,by simp⟩


theorem compact27_actual (c : List ℕ) (H : c∈closeColumns) : Both (finiteSource 17) (columnShape c) := by
  rw [←source_as_rows]
  exact compact27_rows c H

#print axioms list_exact
#print axioms compact27_actual
end
end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
