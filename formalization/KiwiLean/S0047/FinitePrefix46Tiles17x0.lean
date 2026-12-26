import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom54332y98 : Both (rowsShape [5,4,3,3,2]) (columnShape [9,8]) :=
  dual (n:=17) [5,4,3,3,2] [9,8] [2,2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=18495746260992000) (b:=15650246836224000) (by decide +kernel) (by decide) (by decide))


theorem atom54431y11 : SomeSign (rowsShape [5,4,4,3,1]) (columnShape [17]) :=
  single_column (by decide) (by decide) (by decide +kernel)

#print axioms atom54431y11
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
