import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo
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

theorem part22y22 : SomeSign (rowsShape [2,2]) (columnShape [2,2]) :=
  route_atom (n:=4) [2,2] [2,2] [2,2] true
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

theorem part321y6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) :=
  route_atom (n:=6) [3,2,1] [6] [1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  route_atom (n:=8) [3,3,2] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y72 : SomeSign (rowsShape [3,3,3]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,3] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  route_atom (n:=7) [4,1,1,1] [7] [1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  route_atom (n:=8) [4,2,1,1] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y62 : Both (rowsShape [4,3,1]) (columnShape [6,2]) :=
  dual (n:=8) [4,3,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4311y72 : Both (rowsShape [4,3,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433y73 : Both (rowsShape [4,3,3]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,3] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44y44 : SomeSign (rowsShape [4,4]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,4] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y66 : Both (rowsShape [4,4,2,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y75 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,4,2,1,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y84 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [8,4]) :=
  route_atom (n:=12) [4,4,2,1,1] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part443y74 : SomeSign (rowsShape [4,4,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,4,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part443y83 : SomeSign (rowsShape [4,4,3]) (columnShape [8,3]) :=
  route_atom (n:=11) [4,4,3] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y72 : Both (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111y82 : Both (rowsShape [5,2,1,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,2,1,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y64 : Both (rowsShape [5,3,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [5,3,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y73 : Both (rowsShape [5,3,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [5,3,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y82 : Both (rowsShape [5,3,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,3,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y73 : Both (rowsShape [5,3,2]) (columnShape [7,3]) :=
  dual (n:=10) [5,3,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [5,3,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y66 : Both (rowsShape [5,3,3,1]) (columnShape [6,6]) :=
  dual (n:=12) [5,3,3,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : Both (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y84 : Both (rowsShape [5,3,3,1]) (columnShape [8,4]) :=
  dual (n:=12) [5,3,3,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5411y74 : Both (rowsShape [5,4,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y66 : SomeSign (rowsShape [5,4,2,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [5,4,2,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y75 : SomeSign (rowsShape [5,4,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,4,2,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y66 : SomeSign (rowsShape [5,4,3]) (columnShape [6,6]) :=
  route_atom (n:=12) [5,4,3] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y75 : SomeSign (rowsShape [5,4,3]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,4,3] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y84 : Both (rowsShape [5,4,3]) (columnShape [8,4]) :=
  dual (n:=12) [5,4,3] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y66 : SomeSign (rowsShape [5,5,2]) (columnShape [6,6]) :=
  route_atom (n:=12) [5,5,2] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part321y6
end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo
