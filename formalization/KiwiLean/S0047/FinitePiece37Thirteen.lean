import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part333211y76 : SomeSign (rowsShape [3,3,3,2,1,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [3,3,3,2,1,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43222y76 : SomeSign (rowsShape [4,3,2,2,2]) (columnShape [7,6]) :=
  route_atom (n:=13) [4,3,2,2,2] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43321y76 : Both (rowsShape [4,3,3,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,3,3,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43321y85 : Both (rowsShape [4,3,3,2,1]) (columnShape [8,5]) :=
  dual (n:=13) [4,3,3,2,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4333y76 : SomeSign (rowsShape [4,3,3,3]) (columnShape [7,6]) :=
  route_atom (n:=13) [4,3,3,3] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442111y76 : Both (rowsShape [4,4,2,1,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,4,2,1,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53311yd : SomeSign (rowsShape [5,3,3,1,1]) (columnShape [13]) :=
  single_column (by decide) (by decide) (by decide)

theorem part5332y85 : Both (rowsShape [5,3,3,2]) (columnShape [8,5]) :=
  dual (n:=13) [5,3,3,2] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y76 : SomeSign (rowsShape [5,4,2,1,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,4,2,1,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y922 : SomeSign (rowsShape [5,5,3]) (columnShape [9,2,2]) :=
  route_atom (n:=13) [5,5,3] [9,2,2] [3,3,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part62221y76 : SomeSign (rowsShape [6,2,2,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [6,2,2,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6331y76 : Both (rowsShape [6,3,3,1]) (columnShape [7,6]) :=
  dual (n:=13) [6,3,3,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6331y94 : Both (rowsShape [6,3,3,1]) (columnShape [9,4]) :=
  dual (n:=13) [6,3,3,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421y76 : SomeSign (rowsShape [6,4,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [6,4,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421y94 : Both (rowsShape [6,4,2,1]) (columnShape [9,4]) :=
  dual (n:=13) [6,4,2,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part643y76 : SomeSign (rowsShape [6,4,3]) (columnShape [7,6]) :=
  route_atom (n:=13) [6,4,3] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73111y76 : Both (rowsShape [7,3,1,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [7,3,1,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73111y94 : Both (rowsShape [7,3,1,1,1]) (columnShape [9,4]) :=
  dual (n:=13) [7,3,1,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part733y544 : Both (rowsShape [7,3,3]) (columnShape [5,4,4]) :=
  dual (n:=13) [7,3,3] [5,4,4] [3,3,3,3,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part333211y76

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
