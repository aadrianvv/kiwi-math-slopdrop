import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part432211y76 : Both (rowsShape [4,3,2,2,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,3,2,2,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432211y85 : Both (rowsShape [4,3,2,2,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [4,3,2,2,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43321y76 : SomeSign (rowsShape [4,3,3,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [4,3,3,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221y76 : Both (rowsShape [4,4,2,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,4,2,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432y76 : Both (rowsShape [4,4,3,2]) (columnShape [7,6]) :=
  dual (n:=13) [4,4,3,2] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53221y76 : SomeSign (rowsShape [5,3,2,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,3,2,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5422y76 : Both (rowsShape [5,4,2,2]) (columnShape [7,6]) :=
  dual (n:=13) [5,4,2,2] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y76 : Both (rowsShape [5,5,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [5,5,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y76 : Both (rowsShape [5,5,3]) (columnShape [7,6]) :=
  dual (n:=13) [5,5,3] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part643y76 : SomeSign (rowsShape [6,4,3]) (columnShape [7,6]) :=
  route_atom (n:=13) [6,4,3] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7321y76 : Both (rowsShape [7,3,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [7,3,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part7321y76
end
end KiwiLean.S0047.FiniteCore.Pieces
