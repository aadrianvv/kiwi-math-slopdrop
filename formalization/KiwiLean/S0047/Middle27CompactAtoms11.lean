import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part432y54 : Both (rowsShape [4,3,2]) (columnShape [5,4]) :=
  dual (n:=9) [4,3,2] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part432y711 : Both (rowsShape [4,3,2]) (columnShape [7,1,1]) :=
  dual (n:=9) [4,3,2] [7,1,1] [3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part432y54
#print axioms part432y711
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
