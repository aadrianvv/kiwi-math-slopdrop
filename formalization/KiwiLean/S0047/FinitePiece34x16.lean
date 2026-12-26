import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part5533y88 : SomeSign (rowsShape [5,5,3,3]) (columnShape [8,8]) :=
  route_atom (n:=16) [5,5,3,3] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5542y88 : Both (rowsShape [5,5,4,2]) (columnShape [8,8]) :=
  dual (n:=16) [5,5,4,2] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part5542y88
end
end KiwiLean.S0047.FiniteCore.Pieces
