import KiwiLean.S0047.FinitePiece39TilesGood
import KiwiLean.S0047.FinitePiece39Covered

namespace KiwiLean.S0047.FiniteCore.ThirtyNine
noncomputable section
open OAI.Saxl YoungDiagram Shape
set_option maxHeartbeats 1500000

theorem degree_39_optimal (a : Tableau 39 (finiteSource 29)) : OptimalSplitSource a :=
  optimal_of_coverage covered tiles_good a

#print axioms degree_39_optimal
end
end KiwiLean.S0047.FiniteCore.ThirtyNine
