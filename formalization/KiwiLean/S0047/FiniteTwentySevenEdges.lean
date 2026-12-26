import KiwiLean.S0047.FinitePiece27Join
import KiwiLean.S0047.FinitePiece27Covered

namespace KiwiLean.S0047.FiniteCore.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Pieces.TwentySeven
set_option maxHeartbeats 1500000

def Block : Prop := Both (rowsShape [8,6,4,2,1]) (columnShape [7,7,7])

theorem compact_support (H : Block) : Compact := by
  unfold Compact
  simp only [closeColumns,List.forall_mem_cons]
  exact ⟨compact0 H,compact1,compact2,compact3,compact4,compact5,compact6,compact7,
    compact8,compact9,compact10,compact11,compact12,compact13,compact14,compact15,
    compact16,compact17,compact18,compact19,compact20,compact21,compact22,compact23,
    compact24,compact25,compact26,compact27,compact28,compact29,compact30,compact31,
    compact32,compact33,compact34,compact35,compact36,compact37,compact38,by simp⟩

theorem degree_27_of_edges (B : Block) (E : Edge) (a : Tableau 27 (finiteSource 17)) : OptimalSplitSource a :=
  optimal_of_edge covered (compact_support B) E a

#print axioms degree_27_of_edges
end
end KiwiLean.S0047.FiniteCore.TwentySeven
