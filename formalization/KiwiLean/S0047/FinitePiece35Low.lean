import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part1y1 : SomeSign (rowsShape [1]) (columnShape [1]) :=
  single_column (by decide) (by decide) (by decide)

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

theorem part31y22 : SomeSign (rowsShape [3,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [3,1] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part311y5 : SomeSign (rowsShape [3,1,1]) (columnShape [5]) :=
  single_column (by decide) (by decide) (by decide)

theorem part321y222 : Both (rowsShape [3,2,1]) (columnShape [2,2,2]) :=
  dual (n:=6) [3,2,1] [2,2,2] [3,3]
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

theorem part322y52 : SomeSign (rowsShape [3,2,2]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,2,2] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y52 : SomeSign (rowsShape [3,3,1]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,3,1] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y422 : Both (rowsShape [3,3,1,1]) (columnShape [4,2,2]) :=
  dual (n:=8) [3,3,1,1] [4,2,2] [3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y71 : SomeSign (rowsShape [3,3,2]) (columnShape [7,1]) :=
  route_atom (n:=8) [3,3,2] [7,1] [2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  single_column (by decide) (by decide) (by decide)

theorem part3321y522 : Both (rowsShape [3,3,2,1]) (columnShape [5,2,2]) :=
  dual (n:=9) [3,3,2,1] [5,2,2] [3,3,1,1,1]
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

theorem part3322y55 : SomeSign (rowsShape [3,3,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y9 : SomeSign (rowsShape [3,3,3]) (columnShape [9]) :=
  single_column (by decide) (by decide) (by decide)

theorem part4111y43 : Both (rowsShape [4,1,1,1]) (columnShape [4,3]) :=
  dual (n:=7) [4,1,1,1] [4,3] [2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  single_column (by decide) (by decide) (by decide)

theorem part421y52 : Both (rowsShape [4,2,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y2222 : Both (rowsShape [4,2,1,1]) (columnShape [2,2,2,2]) :=
  dual (n:=8) [4,2,1,1] [2,2,2,2] [4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  single_column (by decide) (by decide) (by decide)

theorem part422y2222 : SomeSign (rowsShape [4,2,2]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [4,2,2] [2,2,2,2] [4,4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422y422 : Both (rowsShape [4,2,2]) (columnShape [4,2,2]) :=
  dual (n:=8) [4,2,2] [4,2,2] [3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y54 : Both (rowsShape [4,2,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,2,2,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42211y55 : Both (rowsShape [4,2,2,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,2,2,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42211y82 : Both (rowsShape [4,2,2,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [4,2,2,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y422 : Both (rowsShape [4,3,1]) (columnShape [4,2,2]) :=
  dual (n:=8) [4,3,1] [4,2,2] [3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y22222 : Both (rowsShape [4,3,1,1,1]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [4,3,1,1,1] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y4222 : Both (rowsShape [4,3,1,1,1]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [4,3,1,1,1] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y72 : Both (rowsShape [4,3,2]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,2] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y22222 : Both (rowsShape [4,3,2,1]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [4,3,2,1] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y4222 : Both (rowsShape [4,3,2,1]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [4,3,2,1] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y55 : Both (rowsShape [4,3,2,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,3,2,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y73 : Both (rowsShape [4,3,2,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,2,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321y91 : Both (rowsShape [4,3,2,1]) (columnShape [9,1]) :=
  dual (n:=10) [4,3,2,1] [9,1] [2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4321ya : SomeSign (rowsShape [4,3,2,1]) (columnShape [10]) :=
  single_column (by decide) (by decide) (by decide)

theorem part433y73 : Both (rowsShape [4,3,3]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,3] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44y2222 : SomeSign (rowsShape [4,4]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [4,4] [2,2,2,2] [4,4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y4222 : Both (rowsShape [4,4,2]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [4,4,2] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y44 : SomeSign (rowsShape [5,1,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,1,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part51111y9 : SomeSign (rowsShape [5,1,1,1,1]) (columnShape [9]) :=
  single_column (by decide) (by decide) (by decide)

theorem part521y2222 : SomeSign (rowsShape [5,2,1]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [5,2,1] [2,2,2,2] [4,4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y72 : Both (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52111ya : SomeSign (rowsShape [5,2,1,1,1]) (columnShape [10]) :=
  single_column (by decide) (by decide) (by decide)

theorem part5311y22222 : Both (rowsShape [5,3,1,1]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [5,3,1,1] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y55 : Both (rowsShape [5,3,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [5,3,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5311y82 : Both (rowsShape [5,3,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,3,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y55 : SomeSign (rowsShape [5,3,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,3,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y22222 : SomeSign (rowsShape [5,4,1]) (columnShape [2,2,2,2,2]) :=
  route_atom (n:=10) [5,4,1] [2,2,2,2,2] [5,5] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y55 : SomeSign (rowsShape [5,4,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,4,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y4222 : Both (rowsShape [6,2,1,1]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [6,2,1,1] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y55 : SomeSign (rowsShape [6,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y22222 : Both (rowsShape [6,3,1]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [6,3,1] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y4222 : Both (rowsShape [6,3,1]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [6,3,1] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part1y1

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
