import KiwiLean.S0047.FinitePiece32Join
import KiwiLean.S0047.FinitePiece32Covered

namespace KiwiLean.S0047.FiniteCore.ThirtyTwo
noncomputable section
open OAI.Saxl YoungDiagram Shape Pieces.ThirtyTwo
set_option maxHeartbeats 1500000

theorem compact_support : Compact := by
  unfold Compact
  simp only [closeColumns,List.forall_mem_cons]
  exact ⟨compact0,compact1,compact2,compact3,compact4,compact5,compact6,compact7,
    compact8,compact9,compact10,compact11,compact12,compact13,compact14,compact15,
    compact16,compact17,compact18,compact19,compact20,compact21,compact22,compact23,
    compact24,compact25,compact26,compact27,compact28,compact29,compact30,compact31,
    compact32,compact33,compact34,compact35,compact36,by simp⟩

theorem degree_32_optimal (a : Tableau 32 (finiteSource 22)) : OptimalSplitSource a :=
  optimal_of_coverage covered compact_support a

#print axioms degree_32_optimal
end
end KiwiLean.S0047.FiniteCore.ThirtyTwo
