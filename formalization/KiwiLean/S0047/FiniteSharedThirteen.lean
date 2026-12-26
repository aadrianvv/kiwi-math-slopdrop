import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part43321y94 : SomeSign (rowsShape [4,3,3,2,1]) (columnShape [9,4]) :=
  route_atom (n:=13) [4,3,3,2,1] [9,4] [2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43321ya3 : Both (rowsShape [4,3,3,2,1]) (columnShape [10,3]) :=
  dual (n:=13) [4,3,3,2,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43321yb2 : Both (rowsShape [4,3,3,2,1]) (columnShape [11,2]) :=
  dual (n:=13) [4,3,3,2,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221y94 : SomeSign (rowsShape [4,4,2,2,1]) (columnShape [9,4]) :=
  route_atom (n:=13) [4,4,2,2,1] [9,4] [2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221ya3 : SomeSign (rowsShape [4,4,2,2,1]) (columnShape [10,3]) :=
  route_atom (n:=13) [4,4,2,2,1] [10,3] [2,2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221yb2 : SomeSign (rowsShape [4,4,2,2,1]) (columnShape [11,2]) :=
  route_atom (n:=13) [4,4,2,2,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44311y76 : Both (rowsShape [4,4,3,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,4,3,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44311ya3 : Both (rowsShape [4,4,3,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [4,4,3,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432y922 : SomeSign (rowsShape [4,4,3,2]) (columnShape [9,2,2]) :=
  route_atom (n:=13) [4,4,3,2] [9,2,2] [3,3,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432ya3 : SomeSign (rowsShape [4,4,3,2]) (columnShape [10,3]) :=
  route_atom (n:=13) [4,4,3,2] [10,3] [2,2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432yb2 : SomeSign (rowsShape [4,4,3,2]) (columnShape [11,2]) :=
  route_atom (n:=13) [4,4,3,2] [11,2] [2,2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4441y85 : SomeSign (rowsShape [4,4,4,1]) (columnShape [8,5]) :=
  route_atom (n:=13) [4,4,4,1] [8,5] [2,2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4441ya3 : SomeSign (rowsShape [4,4,4,1]) (columnShape [10,3]) :=
  route_atom (n:=13) [4,4,4,1] [10,3] [2,2,2,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532111yb2 : Both (rowsShape [5,3,2,1,1,1]) (columnShape [11,2]) :=
  dual (n:=13) [5,3,2,1,1,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53311yc1 : Both (rowsShape [5,3,3,1,1]) (columnShape [12,1]) :=
  dual (n:=13) [5,3,3,1,1] [12,1] [2,1,1,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5332yb2 : Both (rowsShape [5,3,3,2]) (columnShape [11,2]) :=
  dual (n:=13) [5,3,3,2] [11,2] [2,2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y94 : Both (rowsShape [5,4,2,1,1]) (columnShape [9,4]) :=
  dual (n:=13) [5,4,2,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211ya3 : Both (rowsShape [5,4,2,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [5,4,2,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211yb2 : Both (rowsShape [5,4,2,1,1]) (columnShape [11,2]) :=
  dual (n:=13) [5,4,2,1,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5422yb2 : SomeSign (rowsShape [5,4,2,2]) (columnShape [11,2]) :=
  route_atom (n:=13) [5,4,2,2] [11,2] [2,2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5431y94 : Both (rowsShape [5,4,3,1]) (columnShape [9,4]) :=
  dual (n:=13) [5,4,3,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5431ya3 : Both (rowsShape [5,4,3,1]) (columnShape [10,3]) :=
  dual (n:=13) [5,4,3,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5431yb2 : SomeSign (rowsShape [5,4,3,1]) (columnShape [11,2]) :=
  route_atom (n:=13) [5,4,3,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part544y76 : SomeSign (rowsShape [5,4,4]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,4,4] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part544y85 : SomeSign (rowsShape [5,4,4]) (columnShape [8,5]) :=
  route_atom (n:=13) [5,4,4] [8,5] [2,2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55111y76 : SomeSign (rowsShape [5,5,1,1,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,5,1,1,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y2222221 : Both (rowsShape [5,5,2,1]) (columnShape [2,2,2,2,2,2,1]) :=
  dual (n:=13) [5,5,2,1] [2,2,2,2,2,2,1] [7,6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y4333 : Both (rowsShape [5,5,2,1]) (columnShape [4,3,3,3]) :=
  dual (n:=13) [5,5,2,1] [4,3,3,3] [4,4,4,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y85 : Both (rowsShape [5,5,2,1]) (columnShape [8,5]) :=
  dual (n:=13) [5,5,2,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y922 : Both (rowsShape [5,5,2,1]) (columnShape [9,2,2]) :=
  dual (n:=13) [5,5,2,1] [9,2,2] [3,3,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y931 : Both (rowsShape [5,5,2,1]) (columnShape [9,3,1]) :=
  dual (n:=13) [5,5,2,1] [9,3,1] [3,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521y94 : Both (rowsShape [5,5,2,1]) (columnShape [9,4]) :=
  dual (n:=13) [5,5,2,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5521ya3 : SomeSign (rowsShape [5,5,2,1]) (columnShape [10,3]) :=
  route_atom (n:=13) [5,5,2,1] [10,3] [2,2,2,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y544 : Both (rowsShape [5,5,3]) (columnShape [5,4,4]) :=
  dual (n:=13) [5,5,3] [5,4,4] [3,3,3,3,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y553 : Both (rowsShape [5,5,3]) (columnShape [5,5,3]) :=
  dual (n:=13) [5,5,3] [5,5,3] [3,3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y733 : Both (rowsShape [5,5,3]) (columnShape [7,3,3]) :=
  dual (n:=13) [5,5,3] [7,3,3] [3,3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y85 : SomeSign (rowsShape [5,5,3]) (columnShape [8,5]) :=
  route_atom (n:=13) [5,5,3] [8,5] [2,2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63211ya3 : Both (rowsShape [6,3,2,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [6,3,2,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63211yb2 : Both (rowsShape [6,3,2,1,1]) (columnShape [11,2]) :=
  dual (n:=13) [6,3,2,1,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6331y922 : Both (rowsShape [6,3,3,1]) (columnShape [9,2,2]) :=
  dual (n:=13) [6,3,3,1] [9,2,2] [3,3,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421y76 : Both (rowsShape [6,4,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [6,4,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421y85 : Both (rowsShape [6,4,2,1]) (columnShape [8,5]) :=
  dual (n:=13) [6,4,2,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part6421y85

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
