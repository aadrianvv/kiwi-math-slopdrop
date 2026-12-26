import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part532221y87 : Both (rowsShape [5,3,2,2,2,1]) (columnShape [8,7]) :=
  dual (n:=15) [5,3,2,2,2,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532221y96 : Both (rowsShape [5,3,2,2,2,1]) (columnShape [9,6]) :=
  dual (n:=15) [5,3,2,2,2,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321111y87 : Both (rowsShape [6,3,2,1,1,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [6,3,2,1,1,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632211y87 : Both (rowsShape [6,3,2,2,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [6,3,2,2,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632211y96 : Both (rowsShape [6,3,2,2,1,1]) (columnShape [9,6]) :=
  dual (n:=15) [6,3,2,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part632211y96
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
