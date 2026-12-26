import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part44331y87 : SomeSign (rowsShape [4,4,3,3,1]) (columnShape [8,7]) :=
  route_atom (n:=15) [4,4,3,3,1] [8,7] [2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4443yd2 : Both (rowsShape [4,4,4,3]) (columnShape [13,2]) :=
  dual (n:=15) [4,4,4,3] [13,2] [2,2,1,1,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4443ye1 : SomeSign (rowsShape [4,4,4,3]) (columnShape [14,1]) :=
  route_atom (n:=15) [4,4,4,3] [14,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542211ya5 : SomeSign (rowsShape [5,4,2,2,1,1]) (columnShape [10,5]) :=
  route_atom (n:=15) [5,4,2,2,1,1] [10,5] [2,2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54411y654 : SomeSign (rowsShape [5,4,4,1,1]) (columnShape [6,5,4]) :=
  route_atom (n:=15) [5,4,4,1,1] [6,5,4] [3,3,3,3,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54411yb4 : SomeSign (rowsShape [5,4,4,1,1]) (columnShape [11,4]) :=
  route_atom (n:=15) [5,4,4,1,1] [11,4] [2,2,2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5442yb4 : SomeSign (rowsShape [5,4,4,2]) (columnShape [11,4]) :=
  route_atom (n:=15) [5,4,4,2] [11,4] [2,2,2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5442yc3 : SomeSign (rowsShape [5,4,4,2]) (columnShape [12,3]) :=
  route_atom (n:=15) [5,4,4,2] [12,3] [2,2,2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5532y87 : Both (rowsShape [5,5,3,2]) (columnShape [8,7]) :=
  dual (n:=15) [5,5,3,2] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5532y96 : Both (rowsShape [5,5,3,2]) (columnShape [9,6]) :=
  dual (n:=15) [5,5,3,2] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5532yb4 : Both (rowsShape [5,5,3,2]) (columnShape [11,4]) :=
  dual (n:=15) [5,5,3,2] [11,4] [2,2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5541y555 : Both (rowsShape [5,5,4,1]) (columnShape [5,5,5]) :=
  dual (n:=15) [5,5,4,1] [5,5,5] [3,3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5541ya5 : Both (rowsShape [5,5,4,1]) (columnShape [10,5]) :=
  dual (n:=15) [5,5,4,1] [10,5] [2,2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63321y555 : Both (rowsShape [6,3,3,2,1]) (columnShape [5,5,5]) :=
  dual (n:=15) [6,3,3,2,1] [5,5,5] [3,3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63321y87 : SomeSign (rowsShape [6,3,3,2,1]) (columnShape [8,7]) :=
  route_atom (n:=15) [6,3,3,2,1] [8,7] [2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part642111yd2 : SomeSign (rowsShape [6,4,2,1,1,1]) (columnShape [13,2]) :=
  route_atom (n:=15) [6,4,2,1,1,1] [13,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65211y87 : Both (rowsShape [6,5,2,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [6,5,2,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65211y96 : Both (rowsShape [6,5,2,1,1]) (columnShape [9,6]) :=
  dual (n:=15) [6,5,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65211ya5 : Both (rowsShape [6,5,2,1,1]) (columnShape [10,5]) :=
  dual (n:=15) [6,5,2,1,1] [10,5] [2,2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6531y87 : Both (rowsShape [6,5,3,1]) (columnShape [8,7]) :=
  dual (n:=15) [6,5,3,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6531y96 : Both (rowsShape [6,5,3,1]) (columnShape [9,6]) :=
  dual (n:=15) [6,5,3,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part6531y96

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
