import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part4321ya : SomeSign (rowsShape [4,3,2,1]) (columnShape [10]) :=
  route_atom (n:=10) [4,3,2,1] [10] [1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part4321ya
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
