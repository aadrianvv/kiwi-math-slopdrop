import KiwiLean.S0047.FinitePiece44All
import KiwiLean.S0047.FiniteFourReduce

namespace KiwiLean.S0047.FiniteCore.Eight.Four
open OAI.Saxl Pieces.FortyFour
noncomputable section

theorem degree_44_optimal (a : Tableau 44 (finiteSource 34)) : OptimalSplitSource a :=
  degree_44_of_cover library_ok covered a

#print axioms degree_44_optimal
end
end KiwiLean.S0047.FiniteCore.Eight.Four
