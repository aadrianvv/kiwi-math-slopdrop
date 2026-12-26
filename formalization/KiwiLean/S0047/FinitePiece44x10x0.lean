import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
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

theorem part211y22 : SomeSign (rowsShape [2,1,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [2,1,1] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part22y22 : SomeSign (rowsShape [2,2]) (columnShape [2,2]) :=
  route_atom (n:=4) [2,2] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part22y4 : SomeSign (rowsShape [2,2]) (columnShape [4]) :=
  route_atom (n:=4) [2,2] [4] [1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part2222y44 : SomeSign (rowsShape [2,2,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [2,2,2,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part31y22 : SomeSign (rowsShape [3,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [3,1] [2,2] [2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part311y5 : SomeSign (rowsShape [3,1,1]) (columnShape [5]) :=
  route_atom (n:=5) [3,1,1] [5] [1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3111y42 : SomeSign (rowsShape [3,1,1,1]) (columnShape [4,2]) :=
  route_atom (n:=6) [3,1,1,1] [4,2] [2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part321y42 : Both (rowsShape [3,2,1]) (columnShape [4,2]) :=
  dual (n:=6) [3,2,1] [4,2] [2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1440) (b:=2880) (by decide +kernel) (by decide) (by decide))

theorem part321y6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) :=
  route_atom (n:=6) [3,2,1] [6] [1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3211y43 : Both (rowsShape [3,2,1,1]) (columnShape [4,3]) :=
  dual (n:=7) [3,2,1,1] [4,3] [2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=20160) (b:=10080) (by decide +kernel) (by decide) (by decide))

theorem part3211y52 : Both (rowsShape [3,2,1,1]) (columnShape [5,2]) :=
  dual (n:=7) [3,2,1,1] [5,2] [2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=10080) (b:=20160) (by decide +kernel) (by decide) (by decide))

theorem part32111y44 : SomeSign (rowsShape [3,2,1,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,2,1,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part322y52 : SomeSign (rowsShape [3,2,2]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,2,2] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3221y44 : SomeSign (rowsShape [3,2,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,2,2,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3221y62 : Both (rowsShape [3,2,2,1]) (columnShape [6,2]) :=
  dual (n:=8) [3,2,2,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=80640) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem part32211y54 : Both (rowsShape [3,2,2,1,1]) (columnShape [5,4]) :=
  dual (n:=9) [3,2,2,1,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part3222y54 : SomeSign (rowsShape [3,2,2,2]) (columnShape [5,4]) :=
  route_atom (n:=9) [3,2,2,2] [5,4] [2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32221y442 : Both (rowsShape [3,2,2,2,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [3,2,2,2,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=21772800) (by decide +kernel) (by decide) (by decide))

theorem part32221y55 : SomeSign (rowsShape [3,2,2,2,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [3,2,2,2,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part331y52 : SomeSign (rowsShape [3,3,1]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,3,1] [5,2] [2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y44 : SomeSign (rowsShape [3,3,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,3,1,1] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3311y62 : Both (rowsShape [3,3,1,1]) (columnShape [6,2]) :=
  dual (n:=8) [3,3,1,1] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=80640) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem part33111y54 : SomeSign (rowsShape [3,3,1,1,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [3,3,1,1,1] [5,4] [2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y44 : SomeSign (rowsShape [3,3,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,3,2] [4,4] [2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part332y62 : Both (rowsShape [3,3,2]) (columnShape [6,2]) :=
  dual (n:=8) [3,3,2] [6,2] [2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=80640) (b:=80640) (by decide +kernel) (by decide) (by decide))

#print axioms part332y62
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
