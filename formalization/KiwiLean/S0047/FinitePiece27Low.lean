import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.TwentySeven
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

theorem part311y5 : SomeSign (rowsShape [3,1,1]) (columnShape [5]) :=
  route_atom (n:=5) [3,1,1] [5] [1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y51 : Both (rowsShape [3,2,1]) (columnShape [5,1]) :=
  dual (n:=6) [3,2,1] [5,1] [2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) :=
  route_atom (n:=6) [3,2,1] [6] [1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part322y52 : SomeSign (rowsShape [3,2,2]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,2,2] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3221y44 : SomeSign (rowsShape [3,2,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,2,2,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32211y54 : Both (rowsShape [3,2,2,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,2,2,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y71 : SomeSign (rowsShape [3,3,2]) (columnShape [7,1]) :=
  route_atom (n:=8) [3,3,2] [7,1] [2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  route_atom (n:=8) [3,3,2] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y54 : Both (rowsShape [3,3,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,3,2,1] [5,4] [2,2,2,2,1]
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

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  route_atom (n:=7) [4,1,1,1] [7] [1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part421y52 : Both (rowsShape [4,2,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y44 : Both (rowsShape [4,2,1,1]) (columnShape [4,4]) :=
  dual (n:=8) [4,2,1,1] [4,4] [2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y71 : Both (rowsShape [4,2,1,1]) (columnShape [7,1]) :=
  dual (n:=8) [4,2,1,1] [7,1] [2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  route_atom (n:=8) [4,2,1,1] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y44 : SomeSign (rowsShape [4,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,2,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y53 : SomeSign (rowsShape [4,2,2]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,2,2] [5,3] [2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y72 : SomeSign (rowsShape [4,2,2,1]) (columnShape [7,2]) :=
  route_atom (n:=9) [4,2,2,1] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42211y442 : Both (rowsShape [4,2,2,1,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,2,2,1,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42211y55 : Both (rowsShape [4,2,2,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,2,2,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4222y55 : SomeSign (rowsShape [4,2,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,2,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y44 : SomeSign (rowsShape [4,3,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,3,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y53 : Both (rowsShape [4,3,1]) (columnShape [5,3]) :=
  dual (n:=8) [4,3,1] [5,3] [2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y62 : Both (rowsShape [4,3,1]) (columnShape [6,2]) :=
  dual (n:=8) [4,3,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4311y72 : Both (rowsShape [4,3,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y54 : Both (rowsShape [4,3,2]) (columnShape [5,4]) :=
  dual (n:=9) [4,3,2] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y711 : Both (rowsShape [4,3,2]) (columnShape [7,1,1]) :=
  dual (n:=9) [4,3,2] [7,1,1] [3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y72 : Both (rowsShape [4,3,2]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,2] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y55 : Both (rowsShape [4,3,2,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,3,2,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y73 : Both (rowsShape [4,3,2,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,2,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321ya : SomeSign (rowsShape [4,3,2,1]) (columnShape [10]) :=
  route_atom (n:=10) [4,3,2,1] [10] [1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y74 : SomeSign (rowsShape [4,3,2,1,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,3,2,1,1] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44y44 : SomeSign (rowsShape [4,4]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,4] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y55 : SomeSign (rowsShape [4,4,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,4,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y73 : SomeSign (rowsShape [4,4,2]) (columnShape [7,3]) :=
  route_atom (n:=10) [4,4,2] [7,3] [2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y72 : Both (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52211y74 : Both (rowsShape [5,2,2,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [5,2,2,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y441 : Both (rowsShape [5,3,1]) (columnShape [4,4,1]) :=
  dual (n:=9) [5,3,1] [4,4,1] [3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [5,3,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,2] [7,4] [2,2,2,2,1,1,1]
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

theorem part622y55 : SomeSign (rowsShape [6,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6221y74 : Both (rowsShape [6,2,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,2,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y65 : Both (rowsShape [6,3,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [6,3,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6411y75 : SomeSign (rowsShape [6,4,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [6,4,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part321y51
end
end KiwiLean.S0047.FiniteCore.Pieces.TwentySeven
