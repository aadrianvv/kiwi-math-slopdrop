import KiwiLean.S0047.FinitePiece43TilesGood
import KiwiLean.S0047.FinitePiece43Covered

namespace KiwiLean.S0047.FiniteCore.FortyThree
noncomputable section
open OAI.Saxl YoungDiagram Shape
set_option maxHeartbeats 1500000

theorem degree_43_optimal (a : Tableau 43 (finiteSource 33)) : OptimalSplitSource a :=
  optimal_of_coverage covered tiles_good a

#print axioms degree_43_optimal
end
end KiwiLean.S0047.FiniteCore.FortyThree
