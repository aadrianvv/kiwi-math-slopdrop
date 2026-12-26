import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom644411y14 : SomeSign (rowsShape [6,4,4,4,1,1]) (columnShape [20]) :=
  single_column (by decide) (by decide) (by decide +kernel)

#print axioms atom644411y14
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
