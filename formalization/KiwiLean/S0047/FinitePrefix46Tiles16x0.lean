import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom4444y10 : SomeSign (rowsShape [4,4,4,4]) (columnShape [16]) :=
  single_column (by decide) (by decide) (by decide +kernel)


theorem atom542221y88 : Both (rowsShape [5,4,2,2,2,1]) (columnShape [8,8]) :=
  dual (n:=16) [5,4,2,2,2,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=669529276416000) (b:=334764638208000) (by decide +kernel) (by decide) (by decide))


theorem atom542221ya6 : Both (rowsShape [5,4,2,2,2,1]) (columnShape [10,6]) :=
  dual (n:=16) [5,4,2,2,2,1] [10,6] [2,2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1339058552832000) (b:=1129830653952000) (by decide +kernel) (by decide) (by decide))

#print axioms atom542221ya6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
