import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part3321y72 : Both (rowsShape [3,3,2,1]) (columnShape [7,2]) :=
  dual (n:=9) [3,3,2,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part33211y55 : SomeSign (rowsShape [3,3,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part3321y72
#print axioms part33211y55
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
