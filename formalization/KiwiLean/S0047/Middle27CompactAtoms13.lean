import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part4321y73 : Both (rowsShape [4,3,2,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,2,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part4321y73
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
