import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part421y52 : Both (rowsShape [4,2,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part4211y44 : Both (rowsShape [4,2,1,1]) (columnShape [4,4]) :=
  dual (n:=8) [4,2,1,1] [4,4] [2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part4211y71 : Both (rowsShape [4,2,1,1]) (columnShape [7,1]) :=
  dual (n:=8) [4,2,1,1] [7,1] [2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  route_atom (n:=8) [4,2,1,1] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part421y52
#print axioms part4211y44
#print axioms part4211y71
#print axioms part4211y8
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
