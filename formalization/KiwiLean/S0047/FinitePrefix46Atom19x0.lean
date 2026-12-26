import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom55432y13 : SomeSign (rowsShape [5,5,4,3,2]) (columnShape [19]) :=
  single_column (by decide) (by decide) (by decide +kernel)

#print axioms atom55432y13
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
