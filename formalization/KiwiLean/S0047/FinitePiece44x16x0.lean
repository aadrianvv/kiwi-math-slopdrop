import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part632221y88 : Both (rowsShape [6,3,2,2,2,1]) (columnShape [8,8]) :=
  dual (n:=16) [6,3,2,2,2,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632221y97 : Both (rowsShape [6,3,2,2,2,1]) (columnShape [9,7]) :=
  dual (n:=16) [6,3,2,2,2,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7321111y88 : Both (rowsShape [7,3,2,1,1,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [7,3,2,1,1,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part7321111y88
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
