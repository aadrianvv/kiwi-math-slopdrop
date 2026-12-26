import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part433y442 : Both (rowsShape [4,3,3]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,3,3] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part433y55 : SomeSign (rowsShape [4,3,3]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,3,3] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433y64 : SomeSign (rowsShape [4,3,3]) (columnShape [6,4]) :=
  route_atom (n:=10) [4,3,3] [6,4] [2,2,2,2,1,1] false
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

theorem part4411y442 : Both (rowsShape [4,4,1,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,4,1,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=14515200) (by decide +kernel) (by decide) (by decide))

theorem part4411y55 : SomeSign (rowsShape [4,4,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,4,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4411y64 : SomeSign (rowsShape [4,4,1,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [4,4,1,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y442 : Both (rowsShape [4,4,2]) (columnShape [4,4,2]) :=
  dual (n:=10) [4,4,2] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part442y55 : SomeSign (rowsShape [4,4,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [4,4,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y64 : SomeSign (rowsShape [4,4,2]) (columnShape [6,4]) :=
  route_atom (n:=10) [4,4,2] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y73 : Both (rowsShape [4,4,2]) (columnShape [7,3]) :=
  dual (n:=10) [4,4,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part5111y44 : SomeSign (rowsShape [5,1,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,1,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y62 : SomeSign (rowsShape [5,1,1,1]) (columnShape [6,2]) :=
  route_atom (n:=8) [5,1,1,1] [6,2] [2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part51111y54 : Both (rowsShape [5,1,1,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [5,1,1,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part51111y9 : SomeSign (rowsShape [5,1,1,1,1]) (columnShape [9]) :=
  route_atom (n:=9) [5,1,1,1,1] [9] [1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part521y44 : SomeSign (rowsShape [5,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,2,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y54 : Both (rowsShape [5,2,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [5,2,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=1451520) (by decide +kernel) (by decide) (by decide))

theorem part5211y63 : Both (rowsShape [5,2,1,1]) (columnShape [6,3]) :=
  dual (n:=9) [5,2,1,1] [6,3] [2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=2177280) (by decide +kernel) (by decide) (by decide))

theorem part5211y72 : Both (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1451520) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part52111y55 : Both (rowsShape [5,2,1,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [5,2,1,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part52111y64 : Both (rowsShape [5,2,1,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [5,2,1,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=36288000) (by decide +kernel) (by decide) (by decide))

theorem part52111y73 : Both (rowsShape [5,2,1,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [5,2,1,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=36288000) (b:=21772800) (by decide +kernel) (by decide) (by decide))

theorem part52111y82 : Both (rowsShape [5,2,1,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,2,1,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=21772800) (by decide +kernel) (by decide) (by decide))

theorem part52111y91 : Both (rowsShape [5,2,1,1,1]) (columnShape [9,1]) :=
  dual (n:=10) [5,2,1,1,1] [9,1] [2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part52111ya : SomeSign (rowsShape [5,2,1,1,1]) (columnShape [10]) :=
  route_atom (n:=10) [5,2,1,1,1] [10] [1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part52111ya
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
