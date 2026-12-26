import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part322y52 : SomeSign (rowsShape [3,2,2]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,2,2] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3221y44 : SomeSign (rowsShape [3,2,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,2,2,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32211y54 : Both (rowsShape [3,2,2,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,2,2,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by intro q; cases q <;> decide +kernel)


#print axioms part322y52
#print axioms part3221y44
#print axioms part32211y54
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
