import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part531y441 : Both (rowsShape [5,3,1]) (columnShape [4,4,1]) :=
  dual (n:=9) [5,3,1] [4,4,1] [3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part531y441
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
