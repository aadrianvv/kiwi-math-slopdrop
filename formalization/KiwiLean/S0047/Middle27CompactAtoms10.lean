import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part431y53 : Both (rowsShape [4,3,1]) (columnShape [5,3]) :=
  dual (n:=8) [4,3,1] [5,3] [2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part431y62 : Both (rowsShape [4,3,1]) (columnShape [6,2]) :=
  dual (n:=8) [4,3,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part4311y72 : Both (rowsShape [4,3,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part431y53
#print axioms part431y62
#print axioms part4311y72
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
