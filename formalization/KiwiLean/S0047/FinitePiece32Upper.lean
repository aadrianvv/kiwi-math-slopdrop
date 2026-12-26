import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part4433y86 : SomeSign (rowsShape [4,4,3,3]) (columnShape [8,6]) :=
  route_atom (n:=14) [4,4,3,3] [8,6] [2,2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4441y76 : SomeSign (rowsShape [4,4,4,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [4,4,4,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y76 : Both (rowsShape [5,4,2,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [5,4,2,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y85 : Both (rowsShape [5,4,2,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [5,4,2,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542111y77 : Both (rowsShape [5,4,2,1,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,4,2,1,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441y77 : SomeSign (rowsShape [5,4,4,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,4,4,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part544111y88 : Both (rowsShape [5,4,4,1,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [5,4,4,1,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211y77 : Both (rowsShape [5,5,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y76 : SomeSign (rowsShape [5,5,3]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,5,3] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63211y76 : Both (rowsShape [6,3,2,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [6,3,2,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6431y77 : Both (rowsShape [6,4,3,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,4,3,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73211y77 : Both (rowsShape [7,3,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [7,3,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part54211y85
end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo
