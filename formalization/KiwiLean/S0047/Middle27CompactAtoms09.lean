import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part4222y55 : SomeSign (rowsShape [4,2,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,2,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y44 : SomeSign (rowsShape [4,3,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,3,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part4222y55
#print axioms part431y44
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
