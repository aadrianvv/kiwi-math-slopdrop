import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part332y8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  route_atom (n:=8) [3,3,2] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3321y54 : Both (rowsShape [3,3,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,3,2,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part3321y72 : Both (rowsShape [3,3,2,1]) (columnShape [7,2]) :=
  dual (n:=9) [3,3,2,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part33211y55 : SomeSign (rowsShape [3,3,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33211y64 : Both (rowsShape [3,3,2,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [3,3,2,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=14515200) (by decide +kernel) (by decide) (by decide))

theorem part3322y55 : SomeSign (rowsShape [3,3,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3322y64 : SomeSign (rowsShape [3,3,2,2]) (columnShape [6,4]) :=
  route_atom (n:=10) [3,3,2,2] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3322y73 : Both (rowsShape [3,3,2,2]) (columnShape [7,3]) :=
  dual (n:=10) [3,3,2,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part333y72 : SomeSign (rowsShape [3,3,3]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,3] [7,2] [2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333y9 : SomeSign (rowsShape [3,3,3]) (columnShape [9]) :=
  route_atom (n:=9) [3,3,3] [9] [1,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y442 : Both (rowsShape [3,3,3,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [3,3,3,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part3331y55 : SomeSign (rowsShape [3,3,3,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,3,3,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y64 : SomeSign (rowsShape [3,3,3,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [3,3,3,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y82 : SomeSign (rowsShape [3,3,3,1]) (columnShape [8,2]) :=
  route_atom (n:=10) [3,3,3,1] [8,2] [2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part411y42 : SomeSign (rowsShape [4,1,1]) (columnShape [4,2]) :=
  route_atom (n:=6) [4,1,1] [4,2] [2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4111y52 : Both (rowsShape [4,1,1,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,1,1,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=10080) (b:=10080) (by decide +kernel) (by decide) (by decide))

theorem part4111y7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  route_atom (n:=7) [4,1,1,1] [7] [1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part421y43 : Both (rowsShape [4,2,1]) (columnShape [4,3]) :=
  dual (n:=7) [4,2,1] [4,3] [2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=20160) (b:=10080) (by decide +kernel) (by decide) (by decide))

theorem part421y52 : Both (rowsShape [4,2,1]) (columnShape [5,2]) :=
  dual (n:=7) [4,2,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=10080) (b:=20160) (by decide +kernel) (by decide) (by decide))

theorem part4211y44 : Both (rowsShape [4,2,1,1]) (columnShape [4,4]) :=
  dual (n:=8) [4,2,1,1] [4,4] [2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=241920) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem part4211y53 : Both (rowsShape [4,2,1,1]) (columnShape [5,3]) :=
  dual (n:=8) [4,2,1,1] [5,3] [2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=161280) (b:=322560) (by decide +kernel) (by decide) (by decide))

theorem part4211y62 : Both (rowsShape [4,2,1,1]) (columnShape [6,2]) :=
  dual (n:=8) [4,2,1,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=241920) (b:=161280) (by decide +kernel) (by decide) (by decide))

theorem part4211y71 : Both (rowsShape [4,2,1,1]) (columnShape [7,1]) :=
  dual (n:=8) [4,2,1,1] [7,1] [2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=80640) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem part4211y8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  route_atom (n:=8) [4,2,1,1] [8] [1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42111y54 : Both (rowsShape [4,2,1,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,2,1,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=1451520) (by decide +kernel) (by decide) (by decide))

theorem part42111y72 : Both (rowsShape [4,2,1,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,2,1,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part422y44 : SomeSign (rowsShape [4,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,2,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part422y44
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
