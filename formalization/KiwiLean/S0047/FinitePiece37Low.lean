import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part1y1 : SomeSign (rowsShape [1]) (columnShape [1]) :=
  single_column (by decide) (by decide) (by decide)

theorem part2y11 : SomeSign (rowsShape [2]) (columnShape [1,1]) :=
  route_atom (n:=2) [2] [1,1] [2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part21y21 : SomeSign (rowsShape [2,1]) (columnShape [2,1]) :=
  route_atom (n:=3) [2,1] [2,1] [2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part21y3 : SomeSign (rowsShape [2,1]) (columnShape [3]) :=
  single_column (by decide) (by decide) (by decide)

theorem part211y22 : SomeSign (rowsShape [2,1,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [2,1,1] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part22y22 : SomeSign (rowsShape [2,2]) (columnShape [2,2]) :=
  route_atom (n:=4) [2,2] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part22y4 : SomeSign (rowsShape [2,2]) (columnShape [4]) :=
  single_column (by decide) (by decide) (by decide)

theorem part221y32 : SomeSign (rowsShape [2,2,1]) (columnShape [3,2]) :=
  route_atom (n:=5) [2,2,1] [3,2] [2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part2222y44 : SomeSign (rowsShape [2,2,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [2,2,2,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3y111 : SomeSign (rowsShape [3]) (columnShape [1,1,1]) :=
  route_atom (n:=3) [3] [1,1,1] [3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part31y22 : SomeSign (rowsShape [3,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [3,1] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part311y32 : Both (rowsShape [3,1,1]) (columnShape [3,2]) :=
  dual (n:=5) [3,1,1] [3,2] [2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part311y41 : SomeSign (rowsShape [3,1,1]) (columnShape [4,1]) :=
  route_atom (n:=5) [3,1,1] [4,1] [2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part311y5 : SomeSign (rowsShape [3,1,1]) (columnShape [5]) :=
  single_column (by decide) (by decide) (by decide)

theorem part3111y33 : SomeSign (rowsShape [3,1,1,1]) (columnShape [3,3]) :=
  route_atom (n:=6) [3,1,1,1] [3,3] [2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3111y42 : SomeSign (rowsShape [3,1,1,1]) (columnShape [4,2]) :=
  route_atom (n:=6) [3,1,1,1] [4,2] [2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32y32 : SomeSign (rowsShape [3,2]) (columnShape [3,2]) :=
  route_atom (n:=5) [3,2] [3,2] [2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32y41 : SomeSign (rowsShape [3,2]) (columnShape [4,1]) :=
  route_atom (n:=5) [3,2] [4,1] [2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y222 : Both (rowsShape [3,2,1]) (columnShape [2,2,2]) :=
  dual (n:=6) [3,2,1] [2,2,2] [3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y33 : SomeSign (rowsShape [3,2,1]) (columnShape [3,3]) :=
  route_atom (n:=6) [3,2,1] [3,3] [2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y42 : Both (rowsShape [3,2,1]) (columnShape [4,2]) :=
  dual (n:=6) [3,2,1] [4,2] [2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y51 : Both (rowsShape [3,2,1]) (columnShape [5,1]) :=
  dual (n:=6) [3,2,1] [5,1] [2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) :=
  single_column (by decide) (by decide) (by decide)

theorem part3211y43 : Both (rowsShape [3,2,1,1]) (columnShape [4,3]) :=
  dual (n:=7) [3,2,1,1] [4,3] [2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3211y52 : Both (rowsShape [3,2,1,1]) (columnShape [5,2]) :=
  dual (n:=7) [3,2,1,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32111y44 : SomeSign (rowsShape [3,2,1,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,2,1,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part322y61 : SomeSign (rowsShape [3,2,2]) (columnShape [6,1]) :=
  route_atom (n:=7) [3,2,2] [6,1] [2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3221y53 : Both (rowsShape [3,2,2,1]) (columnShape [5,3]) :=
  dual (n:=8) [3,2,2,1] [5,3] [2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3221y62 : Both (rowsShape [3,2,2,1]) (columnShape [6,2]) :=
  dual (n:=8) [3,2,2,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32221y55 : SomeSign (rowsShape [3,2,2,2,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,2,2,2,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33y33 : SomeSign (rowsShape [3,3]) (columnShape [3,3]) :=
  route_atom (n:=6) [3,3] [3,3] [2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y322 : SomeSign (rowsShape [3,3,1]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [3,3,1] [3,2,2] [3,3,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y421 : Both (rowsShape [3,3,1]) (columnShape [4,2,1]) :=
  dual (n:=7) [3,3,1] [4,2,1] [3,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y43 : SomeSign (rowsShape [3,3,1]) (columnShape [4,3]) :=
  route_atom (n:=7) [3,3,1] [4,3] [2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y511 : Both (rowsShape [3,3,1]) (columnShape [5,1,1]) :=
  dual (n:=7) [3,3,1] [5,1,1] [3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y52 : SomeSign (rowsShape [3,3,1]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,3,1] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y61 : SomeSign (rowsShape [3,3,1]) (columnShape [6,1]) :=
  route_atom (n:=7) [3,3,1] [6,1] [2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y332 : Both (rowsShape [3,3,1,1]) (columnShape [3,3,2]) :=
  dual (n:=8) [3,3,1,1] [3,3,2] [3,3,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y44 : SomeSign (rowsShape [3,3,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,3,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y53 : SomeSign (rowsShape [3,3,1,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [3,3,1,1] [5,3] [2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y62 : Both (rowsShape [3,3,1,1]) (columnShape [6,2]) :=
  dual (n:=8) [3,3,1,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33111y441 : Both (rowsShape [3,3,1,1,1]) (columnShape [4,4,1]) :=
  dual (n:=9) [3,3,1,1,1] [4,4,1] [3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y44 : SomeSign (rowsShape [3,3,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,3,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y53 : SomeSign (rowsShape [3,3,2]) (columnShape [5,3]) :=
  route_atom (n:=8) [3,3,2] [5,3] [2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y62 : Both (rowsShape [3,3,2]) (columnShape [6,2]) :=
  dual (n:=8) [3,3,2] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y71 : SomeSign (rowsShape [3,3,2]) (columnShape [7,1]) :=
  route_atom (n:=8) [3,3,2] [7,1] [2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  single_column (by decide) (by decide) (by decide)

theorem part3321y441 : Both (rowsShape [3,3,2,1]) (columnShape [4,4,1]) :=
  dual (n:=9) [3,3,2,1] [4,4,1] [3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y54 : Both (rowsShape [3,3,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,3,2,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y63 : Both (rowsShape [3,3,2,1]) (columnShape [6,3]) :=
  dual (n:=9) [3,3,2,1] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y72 : Both (rowsShape [3,3,2,1]) (columnShape [7,2]) :=
  dual (n:=9) [3,3,2,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33211y55 : SomeSign (rowsShape [3,3,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33211y64 : Both (rowsShape [3,3,2,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [3,3,2,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33211y73 : Both (rowsShape [3,3,2,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [3,3,2,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3322y55 : SomeSign (rowsShape [3,3,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y63 : SomeSign (rowsShape [3,3,3]) (columnShape [6,3]) :=
  route_atom (n:=9) [3,3,3] [6,3] [2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y72 : SomeSign (rowsShape [3,3,3]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,3] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y9 : SomeSign (rowsShape [3,3,3]) (columnShape [9]) :=
  single_column (by decide) (by decide) (by decide)

theorem part3331y532 : Both (rowsShape [3,3,3,1]) (columnShape [5,3,2]) :=
  dual (n:=10) [3,3,3,1] [5,3,2] [3,3,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y55 : SomeSign (rowsShape [3,3,3,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,3,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y622 : Both (rowsShape [3,3,3,1]) (columnShape [6,2,2]) :=
  dual (n:=10) [3,3,3,1] [6,2,2] [3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y64 : SomeSign (rowsShape [3,3,3,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [3,3,3,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y73 : Both (rowsShape [3,3,3,1]) (columnShape [7,3]) :=
  dual (n:=10) [3,3,3,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y82 : SomeSign (rowsShape [3,3,3,1]) (columnShape [8,2]) :=
  route_atom (n:=10) [3,3,3,1] [8,2] [2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part411y222 : SomeSign (rowsShape [4,1,1]) (columnShape [2,2,2]) :=
  route_atom (n:=6) [4,1,1] [2,2,2] [3,3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part411y42 : SomeSign (rowsShape [4,1,1]) (columnShape [4,2]) :=
  route_atom (n:=6) [4,1,1] [4,2] [2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y322 : Both (rowsShape [4,1,1,1]) (columnShape [3,2,2]) :=
  dual (n:=7) [4,1,1,1] [3,2,2] [3,3,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y43 : Both (rowsShape [4,1,1,1]) (columnShape [4,3]) :=
  dual (n:=7) [4,1,1,1] [4,3] [2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y52 : Both (rowsShape [4,1,1,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,1,1,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  single_column (by decide) (by decide) (by decide)

theorem part42y321 : Both (rowsShape [4,2]) (columnShape [3,2,1]) :=
  dual (n:=6) [4,2] [3,2,1] [3,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42y33 : SomeSign (rowsShape [4,2]) (columnShape [3,3]) :=
  route_atom (n:=6) [4,2] [3,3] [2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part421y43 : Both (rowsShape [4,2,1]) (columnShape [4,3]) :=
  dual (n:=7) [4,2,1] [4,3] [2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part421y52 : Both (rowsShape [4,2,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y44 : Both (rowsShape [4,2,1,1]) (columnShape [4,4]) :=
  dual (n:=8) [4,2,1,1] [4,4] [2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y53 : SomeSign (rowsShape [4,2,1,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,2,1,1] [5,3] [2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y62 : Both (rowsShape [4,2,1,1]) (columnShape [6,2]) :=
  dual (n:=8) [4,2,1,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y71 : Both (rowsShape [4,2,1,1]) (columnShape [7,1]) :=
  dual (n:=8) [4,2,1,1] [7,1] [2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  single_column (by decide) (by decide) (by decide)

theorem part42111y54 : Both (rowsShape [4,2,1,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,2,1,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42111y63 : Both (rowsShape [4,2,1,1,1]) (columnShape [6,3]) :=
  dual (n:=9) [4,2,1,1,1] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42111y72 : Both (rowsShape [4,2,1,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,2,1,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y44 : SomeSign (rowsShape [4,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,2,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y53 : SomeSign (rowsShape [4,2,2]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,2,2] [5,3] [2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y62 : Both (rowsShape [4,2,2]) (columnShape [6,2]) :=
  dual (n:=8) [4,2,2] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y54 : Both (rowsShape [4,2,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,2,2,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y63 : Both (rowsShape [4,2,2,1]) (columnShape [6,3]) :=
  dual (n:=9) [4,2,2,1] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y72 : Both (rowsShape [4,2,2,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,2,2,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4222y55 : SomeSign (rowsShape [4,2,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,2,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4222y73 : Both (rowsShape [4,2,2,2]) (columnShape [7,3]) :=
  dual (n:=10) [4,2,2,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43y322 : SomeSign (rowsShape [4,3]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [4,3] [3,2,2] [3,3,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43y43 : SomeSign (rowsShape [4,3]) (columnShape [4,3]) :=
  route_atom (n:=7) [4,3] [4,3] [2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y332 : Both (rowsShape [4,3,1]) (columnShape [3,3,2]) :=
  dual (n:=8) [4,3,1] [3,3,2] [3,3,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y422 : Both (rowsShape [4,3,1]) (columnShape [4,2,2]) :=
  dual (n:=8) [4,3,1] [4,2,2] [3,3,1,1]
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

theorem part4311y54 : Both (rowsShape [4,3,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,3,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4311y63 : Both (rowsShape [4,3,1,1]) (columnShape [6,3]) :=
  dual (n:=9) [4,3,1,1] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4311y72 : Both (rowsShape [4,3,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4311y81 : SomeSign (rowsShape [4,3,1,1]) (columnShape [8,1]) :=
  route_atom (n:=9) [4,3,1,1] [8,1] [2,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y442 : Both (rowsShape [4,3,1,1,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,3,1,1,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y64 : Both (rowsShape [4,3,1,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [4,3,1,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y73 : Both (rowsShape [4,3,1,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,1,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y82 : Both (rowsShape [4,3,1,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [4,3,1,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y531 : Both (rowsShape [4,3,2]) (columnShape [5,3,1]) :=
  dual (n:=9) [4,3,2] [5,3,1] [3,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y54 : Both (rowsShape [4,3,2]) (columnShape [5,4]) :=
  dual (n:=9) [4,3,2] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y63 : Both (rowsShape [4,3,2]) (columnShape [6,3]) :=
  dual (n:=9) [4,3,2] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y711 : Both (rowsShape [4,3,2]) (columnShape [7,1,1]) :=
  dual (n:=9) [4,3,2] [7,1,1] [3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y72 : Both (rowsShape [4,3,2]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,2] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y81 : SomeSign (rowsShape [4,3,2]) (columnShape [8,1]) :=
  route_atom (n:=9) [4,3,2] [8,1] [2,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y55 : Both (rowsShape [4,3,2,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,3,2,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y64 : Both (rowsShape [4,3,2,1]) (columnShape [6,4]) :=
  dual (n:=10) [4,3,2,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y73 : Both (rowsShape [4,3,2,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,2,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y811 : Both (rowsShape [4,3,2,1]) (columnShape [8,1,1]) :=
  dual (n:=10) [4,3,2,1] [8,1,1] [3,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y82 : Both (rowsShape [4,3,2,1]) (columnShape [8,2]) :=
  dual (n:=10) [4,3,2,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y91 : Both (rowsShape [4,3,2,1]) (columnShape [9,1]) :=
  dual (n:=10) [4,3,2,1] [9,1] [2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321ya : SomeSign (rowsShape [4,3,2,1]) (columnShape [10]) :=
  single_column (by decide) (by decide) (by decide)

theorem part433y55 : SomeSign (rowsShape [4,3,3]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,3,3] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433y73 : Both (rowsShape [4,3,3]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,3] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433y82 : SomeSign (rowsShape [4,3,3]) (columnShape [8,2]) :=
  route_atom (n:=10) [4,3,3] [8,2] [2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44y44 : SomeSign (rowsShape [4,4]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,4] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part441y54 : SomeSign (rowsShape [4,4,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [4,4,1] [5,4] [2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part441y63 : SomeSign (rowsShape [4,4,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [4,4,1] [6,3] [2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4411y55 : SomeSign (rowsShape [4,4,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,4,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4411y73 : Both (rowsShape [4,4,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,4,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y55 : SomeSign (rowsShape [4,4,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,4,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y73 : Both (rowsShape [4,4,2]) (columnShape [7,3]) :=
  dual (n:=10) [4,4,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y811 : SomeSign (rowsShape [4,4,2]) (columnShape [8,1,1]) :=
  route_atom (n:=10) [4,4,2] [8,1,1] [3,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y422 : SomeSign (rowsShape [5,1,1,1]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [5,1,1,1] [4,2,2] [3,3,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y44 : SomeSign (rowsShape [5,1,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,1,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y62 : SomeSign (rowsShape [5,1,1,1]) (columnShape [6,2]) :=
  route_atom (n:=8) [5,1,1,1] [6,2] [2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y71 : SomeSign (rowsShape [5,1,1,1]) (columnShape [7,1]) :=
  route_atom (n:=8) [5,1,1,1] [7,1] [2,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part51111y9 : SomeSign (rowsShape [5,1,1,1,1]) (columnShape [9]) :=
  single_column (by decide) (by decide) (by decide)

theorem part521y44 : SomeSign (rowsShape [5,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,2,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y54 : Both (rowsShape [5,2,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [5,2,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y63 : Both (rowsShape [5,2,1,1]) (columnShape [6,3]) :=
  dual (n:=9) [5,2,1,1] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y72 : Both (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111y64 : Both (rowsShape [5,2,1,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [5,2,1,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111y91 : Both (rowsShape [5,2,1,1,1]) (columnShape [9,1]) :=
  dual (n:=10) [5,2,1,1,1] [9,1] [2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111ya : SomeSign (rowsShape [5,2,1,1,1]) (columnShape [10]) :=
  single_column (by decide) (by decide) (by decide)

theorem part5221y55 : SomeSign (rowsShape [5,2,2,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,2,2,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5221y64 : Both (rowsShape [5,2,2,1]) (columnShape [6,4]) :=
  dual (n:=10) [5,2,2,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5221y73 : Both (rowsShape [5,2,2,1]) (columnShape [7,3]) :=
  dual (n:=10) [5,2,2,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y441 : Both (rowsShape [5,3,1]) (columnShape [4,4,1]) :=
  dual (n:=9) [5,3,1] [4,4,1] [3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y54 : Both (rowsShape [5,3,1]) (columnShape [5,4]) :=
  dual (n:=9) [5,3,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y621 : Both (rowsShape [5,3,1]) (columnShape [6,2,1]) :=
  dual (n:=9) [5,3,1] [6,2,1] [3,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y63 : SomeSign (rowsShape [5,3,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [5,3,1] [6,3] [2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y55 : Both (rowsShape [5,3,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [5,3,1,1] [5,5] [2,2,2,2,2]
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

theorem part532y55 : SomeSign (rowsShape [5,3,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,3,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y631 : Both (rowsShape [5,3,2]) (columnShape [6,3,1]) :=
  dual (n:=10) [5,3,2] [6,3,1] [3,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y64 : Both (rowsShape [5,3,2]) (columnShape [6,4]) :=
  dual (n:=10) [5,3,2] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y73 : Both (rowsShape [5,3,2]) (columnShape [7,3]) :=
  dual (n:=10) [5,3,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y55 : SomeSign (rowsShape [5,4,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,4,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y631 : Both (rowsShape [5,4,1]) (columnShape [6,3,1]) :=
  dual (n:=10) [5,4,1] [6,3,1] [3,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y64 : SomeSign (rowsShape [5,4,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [5,4,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y55 : SomeSign (rowsShape [6,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y64 : SomeSign (rowsShape [6,2,1,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [6,2,1,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y55 : SomeSign (rowsShape [6,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63y3222 : SomeSign (rowsShape [6,3]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [6,3] [3,2,2,2] [4,4,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y442 : Both (rowsShape [6,3,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [6,3,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y532 : Both (rowsShape [6,3,1]) (columnShape [5,3,2]) :=
  dual (n:=10) [6,3,1] [5,3,2] [3,3,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y541 : Both (rowsShape [6,3,1]) (columnShape [5,4,1]) :=
  dual (n:=10) [6,3,1] [5,4,1] [3,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y622 : SomeSign (rowsShape [6,3,1]) (columnShape [6,2,2]) :=
  route_atom (n:=10) [6,3,1] [6,2,2] [3,3,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part1y1

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
