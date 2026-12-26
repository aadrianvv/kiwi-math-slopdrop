import KiwiLean.S0047.FinitePiece41TilesGood
import KiwiLean.S0047.FinitePiece41Covered

namespace KiwiLean.S0047.FiniteCore.FortyOne
noncomputable section
open OAI.Saxl YoungDiagram Shape
set_option maxHeartbeats 1500000

theorem degree_41_optimal (a : Tableau 41 (finiteSource 31)) : OptimalSplitSource a :=
  optimal_of_coverage covered tiles_good a

#print axioms degree_41_optimal
end
end KiwiLean.S0047.FiniteCore.FortyOne
