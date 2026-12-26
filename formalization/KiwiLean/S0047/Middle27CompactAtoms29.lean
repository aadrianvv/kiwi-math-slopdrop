import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part6411y75 : SomeSign (rowsShape [6,4,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [6,4,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part6411y75
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
