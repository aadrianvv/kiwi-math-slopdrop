import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part333y72 : SomeSign (rowsShape [3,3,3]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,3] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y9 : SomeSign (rowsShape [3,3,3]) (columnShape [9]) :=
  route_atom (n:=9) [3,3,3] [9] [1,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  route_atom (n:=7) [4,1,1,1] [7] [1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part333y72
#print axioms part333y9
#print axioms part4111y7
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
