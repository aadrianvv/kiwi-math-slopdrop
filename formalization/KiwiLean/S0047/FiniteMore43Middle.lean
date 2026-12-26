import KiwiLean.S0047.FinitePieceTurnSupport
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.More43
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part44221y94 : Both (rowsShape [4,4,2,2,1]) (columnShape [9,4]) :=
  dual (n:=13) [4,4,2,2,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221yb2 : Both (rowsShape [4,4,2,2,1]) (columnShape [11,2]) :=
  dual (n:=13) [4,4,2,2,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442211y77 : SomeSign (rowsShape [4,4,2,2,1,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [4,4,2,2,1,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432y85 : SomeSign (rowsShape [4,4,3,2]) (columnShape [8,5]) :=
  route_atom (n:=13) [4,4,3,2] [8,5] [2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432y931 : SomeSign (rowsShape [4,4,3,2]) (columnShape [9,3,1]) :=
  route_atom (n:=13) [4,4,3,2] [9,3,1] [3,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432y94 : Both (rowsShape [4,4,3,2]) (columnShape [9,4]) :=
  dual (n:=13) [4,4,3,2] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53221y76 : Both (rowsShape [5,3,2,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [5,3,2,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53222y95 : Both (rowsShape [5,3,2,2,2]) (columnShape [9,5]) :=
  dual (n:=14) [5,3,2,2,2] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53222ya4 : SomeSign (rowsShape [5,3,2,2,2]) (columnShape [10,4]) :=
  route_atom (n:=14) [5,3,2,2,2] [10,4] [2,2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5332ya3 : SomeSign (rowsShape [5,3,3,2]) (columnShape [10,3]) :=
  route_atom (n:=13) [5,3,3,2] [10,3] [2,2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5411111y95 : SomeSign (rowsShape [5,4,1,1,1,1,1]) (columnShape [9,5]) :=
  route_atom (n:=14) [5,4,1,1,1,1,1] [9,5] [2,2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5422y85 : Both (rowsShape [5,4,2,2]) (columnShape [8,5]) :=
  dual (n:=13) [5,4,2,2] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5422y94 : Both (rowsShape [5,4,2,2]) (columnShape [9,4]) :=
  dual (n:=13) [5,4,2,2] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5422ya3 : Both (rowsShape [5,4,2,2]) (columnShape [10,3]) :=
  dual (n:=13) [5,4,2,2] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5431y85 : Both (rowsShape [5,4,3,1]) (columnShape [8,5]) :=
  dual (n:=13) [5,4,3,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5432y95 : SomeSign (rowsShape [5,4,3,2]) (columnShape [9,5]) :=
  route_atom (n:=14) [5,4,3,2] [9,5] [2,2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5432ya22 : SomeSign (rowsShape [5,4,3,2]) (columnShape [10,2,2]) :=
  route_atom (n:=14) [5,4,3,2] [10,2,2] [3,3,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441y95 : SomeSign (rowsShape [5,4,4,1]) (columnShape [9,5]) :=
  route_atom (n:=14) [5,4,4,1] [9,5] [2,2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211y86 : Both (rowsShape [5,5,2,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,5,2,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211yb3 : Both (rowsShape [5,5,2,1,1]) (columnShape [11,3]) :=
  dual (n:=14) [5,5,2,1,1] [11,3] [2,2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63221y86 : Both (rowsShape [6,3,2,2,1]) (columnShape [8,6]) :=
  dual (n:=14) [6,3,2,2,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6422y77 : Both (rowsShape [6,4,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [6,4,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part6422y77

end
end KiwiLean.S0047.FiniteCore.Pieces.More43
