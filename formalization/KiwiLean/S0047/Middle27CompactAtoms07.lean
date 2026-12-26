import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part42211y442 : Both (rowsShape [4,2,2,1,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,2,2,1,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part42211y442
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
