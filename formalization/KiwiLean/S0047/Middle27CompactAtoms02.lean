import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part332y71 : SomeSign (rowsShape [3,3,2]) (columnShape [7,1]) :=
  route_atom (n:=8) [3,3,2] [7,1] [2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  route_atom (n:=8) [3,3,2] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y54 : Both (rowsShape [3,3,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,3,2,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part332y71
#print axioms part332y8
#print axioms part3321y54
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
