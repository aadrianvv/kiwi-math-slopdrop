import KiwiLean.S0047.FinitePiece35Join0
import KiwiLean.S0047.FinitePiece35Join1
import KiwiLean.S0047.FinitePiece35Join2
import KiwiLean.S0047.FinitePiece35Covered

namespace KiwiLean.S0047.FiniteCore.ThirtyFive
noncomputable section
open OAI.Saxl YoungDiagram Shape Pieces.ThirtyFive
set_option maxHeartbeats 1500000

theorem compact_support : Compact := by
  unfold Compact
  simp only [closeColumns,List.forall_mem_cons]
  exact ⟨compact0,compact1,compact2,compact3,compact4,compact5,compact6,compact7,
    compact8,compact9,compact10,compact11,compact12,compact13,compact14,compact15,
    compact16,compact17,compact18,compact19,compact20,compact21,compact22,compact23,
    compact24,compact25,compact26,compact27,compact28,compact29,compact30,compact31,
    compact32,compact33,compact34,compact35,compact36,compact37,compact38,compact39,
    compact40,compact41,compact42,compact43,compact44,compact45,compact46,compact47,
    compact48,compact49,compact50,compact51,compact52,compact53,compact54,compact55,
    compact56,compact57,compact58,compact59,compact60,compact61,compact62,compact63,
    compact64,compact65,compact66,compact67,compact68,compact69,compact70,compact71,
    compact72,compact73,compact74,compact75,compact76,compact77,compact78,compact79,
    compact80,compact81,compact82,compact83,compact84,compact85,compact86,compact87,
    compact88,compact89,compact90,compact91,compact92,compact93,compact94,compact95,
    compact96,compact97,compact98,compact99,compact100,by simp⟩

theorem degree_35_optimal (a : Tableau 35 (finiteSource 25)) : OptimalSplitSource a :=
  optimal_of_coverage covered compact_support a

#print axioms degree_35_optimal
end
end KiwiLean.S0047.FiniteCore.ThirtyFive
