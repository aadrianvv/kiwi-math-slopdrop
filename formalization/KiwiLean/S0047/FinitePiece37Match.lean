import KiwiLean.S0047.FinitePiece37Plans
import KiwiLean.S0047.FinitePiece37Predicate

namespace KiwiLean.S0047.FiniteCore.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Pieces
theorem plans_match : matching tiles (finiteSourceRows 27) closeColumns plans = true := by
  decide +kernel

#print axioms plans_match

end
end KiwiLean.S0047.FiniteCore.ThirtySeven
