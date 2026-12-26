import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part1y1 : SomeSign (rowsShape [1]) (columnShape [1]) :=
  route_atom (n:=1) [1] [1] [1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part21y3 : SomeSign (rowsShape [2,1]) (columnShape [3]) :=
  route_atom (n:=3) [2,1] [3] [1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part22y4 : SomeSign (rowsShape [2,2]) (columnShape [4]) :=
  route_atom (n:=4) [2,2] [4] [1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part31y22 : SomeSign (rowsShape [3,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [3,1] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part311y5 : SomeSign (rowsShape [3,1,1]) (columnShape [5]) :=
  route_atom (n:=5) [3,1,1] [5] [1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y51 : Both (rowsShape [3,2,1]) (columnShape [5,1]) :=
  dual (n:=6) [3,2,1] [5,1] [2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) :=
  route_atom (n:=6) [3,2,1] [6] [1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y43 : SomeSign (rowsShape [3,3,1]) (columnShape [4,3]) :=
  route_atom (n:=7) [3,3,1] [4,3] [2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  route_atom (n:=8) [3,3,2] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y72 : Both (rowsShape [3,3,2,1]) (columnShape [7,2]) :=
  dual (n:=9) [3,3,2,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33211y55 : SomeSign (rowsShape [3,3,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y72 : SomeSign (rowsShape [3,3,3]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,3] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y9 : SomeSign (rowsShape [3,3,3]) (columnShape [9]) :=
  route_atom (n:=9) [3,3,3] [9] [1,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y73 : Both (rowsShape [3,3,3,1]) (columnShape [7,3]) :=
  dual (n:=10) [3,3,3,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y82 : SomeSign (rowsShape [3,3,3,1]) (columnShape [8,2]) :=
  route_atom (n:=10) [3,3,3,1] [8,2] [2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  route_atom (n:=7) [4,1,1,1] [7] [1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part421y52 : Both (rowsShape [4,2,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  route_atom (n:=8) [4,2,1,1] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y73 : Both (rowsShape [4,4,2]) (columnShape [7,3]) :=
  dual (n:=10) [4,4,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part51111y9 : SomeSign (rowsShape [5,1,1,1,1]) (columnShape [9]) :=
  route_atom (n:=9) [5,1,1,1,1] [9] [1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part521y44 : SomeSign (rowsShape [5,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,2,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y72 : Both (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111y73 : Both (rowsShape [5,2,1,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [5,2,1,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111ya : SomeSign (rowsShape [5,2,1,1,1]) (columnShape [10]) :=
  route_atom (n:=10) [5,2,1,1,1] [10] [1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y55 : Both (rowsShape [5,3,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [5,3,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y73 : Both (rowsShape [5,3,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [5,3,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y82 : Both (rowsShape [5,3,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,3,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y55 : SomeSign (rowsShape [6,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y64 : SomeSign (rowsShape [6,2,1,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [6,2,1,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y73 : SomeSign (rowsShape [6,2,1,1]) (columnShape [7,3]) :=
  route_atom (n:=10) [6,2,1,1] [7,3] [2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part1y1

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
