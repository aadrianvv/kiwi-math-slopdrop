import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part43211y74 : SomeSign (rowsShape [4,3,2,1,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,3,2,1,1] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part43211y74
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
