import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom443211y96 : Both (rowsShape [4,4,3,2,1,1]) (columnShape [9,6]) :=
  dual (n:=15) [4,4,3,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=39230231040000) (b:=49691625984000) (by decide +kernel) (by decide) (by decide))

theorem atom4443yf : SomeSign (rowsShape [4,4,4,3]) (columnShape [15]) :=
  single_column (by decide) (by decide) (by decide +kernel)

theorem atom5442y96 : Both (rowsShape [5,4,4,2]) (columnShape [9,6]) :=
  dual (n:=15) [5,4,4,2] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=13076743680000) (b:=20922789888000) (by decide +kernel) (by decide) (by decide))

theorem atom6531ya5 : Both (rowsShape [6,5,3,1]) (columnShape [10,5]) :=
  dual (n:=15) [6,5,3,1] [10,5] [2,2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=10461394944000) (b:=5230697472000) (by decide +kernel) (by decide) (by decide))


theorem atom654y87 : SomeSign (rowsShape [6,5,4]) (columnShape [8,7]) :=
  ordinary (n:=15) [6,5,4] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom7521y555 : Both (rowsShape [7,5,2,1]) (columnShape [5,5,5]) :=
  dual (n:=15) [7,5,2,1] [5,5,5] [3,3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=47076277248000) (b:=36614882304000) (by decide +kernel) (by decide) (by decide))

#print axioms atom7521y555
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
