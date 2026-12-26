import KiwiLean.S0047.FiniteSevenThreeSupport
import KiwiLean.S0047.FinitePiece34Join0
import KiwiLean.S0047.FinitePiece34Join1
import KiwiLean.S0047.FinitePiece34Join2

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem compact_support : Seven.Compact := by
  unfold Seven.Compact
  simp only [Seven.closeColumns,List.forall_mem_cons]
  exact ⟨compact0,compact1,compact2,compact3,compact4,compact5,compact6,compact7,compact8,
    compact9,compact10,compact11,compact12,compact13,compact14,compact15,compact16,compact17,
    compact18,compact19,compact20,compact21,compact22,compact23,compact24,compact25,compact26,
    compact27,compact28,compact29,compact30,compact31,compact32,compact33,compact34,compact35,
    compact36,compact37,compact38,compact39,compact40,compact41,compact42,compact43,compact44,
    compact45,compact46,compact47,compact48,compact49,compact50,compact51,compact52,compact53,
    compact54,compact55,compact56,compact57,compact58,compact59,compact60,compact61,compact62,
    compact63,compact64,compact65,compact66,compact67,compact68,compact69,compact70,compact71,
    compact72,compact73,compact74,compact75,compact76,compact77,compact78,compact79,compact80,by simp⟩

#print axioms compact_support
end
end KiwiLean.S0047.FiniteCore.Pieces
