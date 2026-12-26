import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part52211y74 : Both (rowsShape [5,2,2,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [5,2,2,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part52211y74
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
