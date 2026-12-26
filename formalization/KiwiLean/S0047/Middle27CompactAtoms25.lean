import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part622y55 : SomeSign (rowsShape [6,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part622y55
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
