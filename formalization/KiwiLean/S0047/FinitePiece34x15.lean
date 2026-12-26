import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part5433y87 : SomeSign (rowsShape [5,4,3,3]) (columnShape [8,7]) :=
  route_atom (n:=15) [5,4,3,3] [8,7] [2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5541y87 : Both (rowsShape [5,5,4,1]) (columnShape [8,7]) :=
  dual (n:=15) [5,5,4,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7422y87 : Both (rowsShape [7,4,2,2]) (columnShape [8,7]) :=
  dual (n:=15) [7,4,2,2] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part7422y87
end
end KiwiLean.S0047.FiniteCore.Pieces
