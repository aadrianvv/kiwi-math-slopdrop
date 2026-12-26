import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom6422111ya7 : Both (rowsShape [6,4,2,2,1,1,1]) (columnShape [10,7]) :=
  dual (n:=17) [6,4,2,2,1,1,1] [10,7] [2,2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=60466862776320000) (b:=64023737057280000) (by decide +kernel) (by decide) (by decide))


theorem atom642221y98 : Both (rowsShape [6,4,2,2,2,1]) (columnShape [9,8]) :=
  dual (n:=17) [6,4,2,2,2,1] [9,8] [2,2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=35568742809600000) (b:=33434618241024000) (by decide +kernel) (by decide) (by decide))

#print axioms atom642221y98
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
