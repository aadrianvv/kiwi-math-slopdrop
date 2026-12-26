import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part422y62 : Both (rowsShape [4,2,2]) (columnShape [6,2]) :=
  dual (n:=8) [4,2,2] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=80640) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem part4221y54 : Both (rowsShape [4,2,2,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,2,2,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2177280) (b:=1451520) (by decide +kernel) (by decide) (by decide))

theorem part4221y72 : Both (rowsShape [4,2,2,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,2,2,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part42211y55 : Both (rowsShape [4,2,2,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,2,2,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part42211y64 : Both (rowsShape [4,2,2,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [4,2,2,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=29030400) (by decide +kernel) (by decide) (by decide))

theorem part42211y73 : Both (rowsShape [4,2,2,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,2,2,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=14515200) (by decide +kernel) (by decide) (by decide))

theorem part42211y82 : Both (rowsShape [4,2,2,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [4,2,2,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part4222y55 : SomeSign (rowsShape [4,2,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,2,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4222y64 : SomeSign (rowsShape [4,2,2,2]) (columnShape [6,4]) :=
  route_atom (n:=10) [4,2,2,2] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4222y73 : Both (rowsShape [4,2,2,2]) (columnShape [7,3]) :=
  dual (n:=10) [4,2,2,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part431y44 : SomeSign (rowsShape [4,3,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,3,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part431y62 : Both (rowsShape [4,3,1]) (columnShape [6,2]) :=
  dual (n:=8) [4,3,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=80640) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem part4311y54 : Both (rowsShape [4,3,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [4,3,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2177280) (b:=1451520) (by decide +kernel) (by decide) (by decide))

theorem part4311y72 : Both (rowsShape [4,3,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part4311y81 : SomeSign (rowsShape [4,3,1,1]) (columnShape [8,1]) :=
  route_atom (n:=9) [4,3,1,1] [8,1] [2,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y442 : Both (rowsShape [4,3,1,1,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,3,1,1,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=72576000) (b:=65318400) (by decide +kernel) (by decide) (by decide))

theorem part43111y55 : SomeSign (rowsShape [4,3,1,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,3,1,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43111y622 : Both (rowsShape [4,3,1,1,1]) (columnShape [6,2,2]) :=
  dual (n:=10) [4,3,1,1,1] [6,2,2] [3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=72576000) (b:=50803200) (by decide +kernel) (by decide) (by decide))

theorem part43111y64 : Both (rowsShape [4,3,1,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [4,3,1,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=29030400) (by decide +kernel) (by decide) (by decide))

theorem part43111y82 : Both (rowsShape [4,3,1,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [4,3,1,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part432y54 : Both (rowsShape [4,3,2]) (columnShape [5,4]) :=
  dual (n:=9) [4,3,2] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part432y72 : Both (rowsShape [4,3,2]) (columnShape [7,2]) :=
  dual (n:=9) [4,3,2] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part4321y55 : Both (rowsShape [4,3,2,1]) (columnShape [5,5]) :=
  dual (n:=10) [4,3,2,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=36288000) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part4321y64 : Both (rowsShape [4,3,2,1]) (columnShape [6,4]) :=
  dual (n:=10) [4,3,2,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=43545600) (b:=65318400) (by decide +kernel) (by decide) (by decide))

theorem part4321y73 : Both (rowsShape [4,3,2,1]) (columnShape [7,3]) :=
  dual (n:=10) [4,3,2,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=58060800) (b:=50803200) (by decide +kernel) (by decide) (by decide))

theorem part4321y82 : Both (rowsShape [4,3,2,1]) (columnShape [8,2]) :=
  dual (n:=10) [4,3,2,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=29030400) (b:=29030400) (by decide +kernel) (by decide) (by decide))

theorem part4321ya : SomeSign (rowsShape [4,3,2,1]) (columnShape [10]) :=
  route_atom (n:=10) [4,3,2,1] [10] [1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part4321ya
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
