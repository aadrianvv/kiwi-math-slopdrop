import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part443111ya4 : Both (rowsShape [4,4,3,1,1,1]) (columnShape [10,4]) :=
  dual (n:=14) [4,4,3,1,1,1] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44411y662 : SomeSign (rowsShape [4,4,4,1,1]) (columnShape [6,6,2]) :=
  route_atom (n:=14) [4,4,4,1,1] [6,6,2] [3,3,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44411ya4 : SomeSign (rowsShape [4,4,4,1,1]) (columnShape [10,4]) :=
  route_atom (n:=14) [4,4,4,1,1] [10,4] [2,2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4442y644 : SomeSign (rowsShape [4,4,4,2]) (columnShape [6,4,4]) :=
  route_atom (n:=14) [4,4,4,2] [6,4,4] [3,3,3,3,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4442y95 : Both (rowsShape [4,4,4,2]) (columnShape [9,5]) :=
  dual (n:=14) [4,4,4,2] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4442yc2 : SomeSign (rowsShape [4,4,4,2]) (columnShape [12,2]) :=
  route_atom (n:=14) [4,4,4,2] [12,2] [2,2,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221yc2 : SomeSign (rowsShape [5,4,2,2,1]) (columnShape [12,2]) :=
  route_atom (n:=14) [5,4,2,2,1] [12,2] [2,2,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54311yc2 : Both (rowsShape [5,4,3,1,1]) (columnShape [12,2]) :=
  dual (n:=14) [5,4,3,1,1] [12,2] [2,2,1,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5432y77 : Both (rowsShape [5,4,3,2]) (columnShape [7,7]) :=
  dual (n:=14) [5,4,3,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441y554 : SomeSign (rowsShape [5,4,4,1]) (columnShape [5,5,4]) :=
  route_atom (n:=14) [5,4,4,1] [5,5,4] [3,3,3,3,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441yb3 : SomeSign (rowsShape [5,4,4,1]) (columnShape [11,3]) :=
  route_atom (n:=14) [5,4,4,1] [11,3] [2,2,2,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211y95 : Both (rowsShape [5,5,2,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [5,5,2,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211ya4 : Both (rowsShape [5,5,2,1,1]) (columnShape [10,4]) :=
  dual (n:=14) [5,5,2,1,1] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531y86 : Both (rowsShape [5,5,3,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,5,3,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531y95 : Both (rowsShape [5,5,3,1]) (columnShape [9,5]) :=
  dual (n:=14) [5,5,3,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531ya22 : Both (rowsShape [5,5,3,1]) (columnShape [10,2,2]) :=
  dual (n:=14) [5,5,3,1] [10,2,2] [3,3,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531ya4 : Both (rowsShape [5,5,3,1]) (columnShape [10,4]) :=
  dual (n:=14) [5,5,3,1] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531yb3 : SomeSign (rowsShape [5,5,3,1]) (columnShape [11,3]) :=
  route_atom (n:=14) [5,5,3,1] [11,3] [2,2,2,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63311y644 : Both (rowsShape [6,3,3,1,1]) (columnShape [6,4,4]) :=
  dual (n:=14) [6,3,3,1,1] [6,4,4] [3,3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63311y653 : Both (rowsShape [6,3,3,1,1]) (columnShape [6,5,3]) :=
  dual (n:=14) [6,3,3,1,1] [6,5,3] [3,3,3,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part64211yc2 : SomeSign (rowsShape [6,4,2,1,1]) (columnShape [12,2]) :=
  route_atom (n:=14) [6,4,2,1,1] [12,2] [2,2,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6431y86 : SomeSign (rowsShape [6,4,3,1]) (columnShape [8,6]) :=
  route_atom (n:=14) [6,4,3,1] [8,6] [2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6521y77 : SomeSign (rowsShape [6,5,2,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,5,2,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6521y86 : Both (rowsShape [6,5,2,1]) (columnShape [8,6]) :=
  dual (n:=14) [6,5,2,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6521y95 : Both (rowsShape [6,5,2,1]) (columnShape [9,5]) :=
  dual (n:=14) [6,5,2,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part731111y77 : SomeSign (rowsShape [7,3,1,1,1,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [7,3,1,1,1,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part731111y77

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
