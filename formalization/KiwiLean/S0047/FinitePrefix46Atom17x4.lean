import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom642221ya7 : Both (rowsShape [6,4,2,2,2,1]) (columnShape [10,7]) :=
  dual (n:=17) [6,4,2,2,2,1] [10,7] [2,2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=49084865077248000) (b:=52641739358208000) (by decide +kernel) (by decide) (by decide))

#print axioms atom642221ya7
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
