import KiwiLean.S0047.Middle27SlimPieces

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part422y44 : SomeSign (rowsShape [4,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,2,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y53 : SomeSign (rowsShape [4,2,2]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,2,2] [5,3] [2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y72 : SomeSign (rowsShape [4,2,2,1]) (columnShape [7,2]) :=
  route_atom (n:=9) [4,2,2,1] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)


#print axioms part422y44
#print axioms part422y53
#print axioms part4221y72
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
