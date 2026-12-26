import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom55222y10 : SomeSign (rowsShape [5,5,2,2,2]) (columnShape [16]) :=
  single_column (by decide) (by decide) (by decide +kernel)


theorem atom742111y97 : SomeSign (rowsShape [7,4,2,1,1,1]) (columnShape [9,7]) :=
  ordinary (n:=16) [7,4,2,1,1,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

#print axioms atom742111y97
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
