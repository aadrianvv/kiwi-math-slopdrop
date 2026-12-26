import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part11y11 : SomeSign (rowsShape [1,1]) (columnShape [1,1]) :=
  route_atom (n:=2) [1,1] [1,1] [2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part111y111 : SomeSign (rowsShape [1,1,1]) (columnShape [1,1,1]) :=
  route_atom (n:=3) [1,1,1] [1,1,1] [3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part1111y1111 : SomeSign (rowsShape [1,1,1,1]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [1,1,1,1] [1,1,1,1] [4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part21y111 : SomeSign (rowsShape [2,1]) (columnShape [1,1,1]) :=
  route_atom (n:=3) [2,1] [1,1,1] [3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part211y1111 : SomeSign (rowsShape [2,1,1]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [2,1,1] [1,1,1,1] [4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part211y211 : SomeSign (rowsShape [2,1,1]) (columnShape [2,1,1]) :=
  route_atom (n:=4) [2,1,1] [2,1,1] [3,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part211y31 : SomeSign (rowsShape [2,1,1]) (columnShape [3,1]) :=
  route_atom (n:=4) [2,1,1] [3,1] [2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part22y1111 : SomeSign (rowsShape [2,2]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [2,2] [1,1,1,1] [4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part222y33 : SomeSign (rowsShape [2,2,2]) (columnShape [3,3]) :=
  route_atom (n:=6) [2,2,2] [3,3] [2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part31y1111 : SomeSign (rowsShape [3,1]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [3,1] [1,1,1,1] [4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part31y211 : SomeSign (rowsShape [3,1]) (columnShape [2,1,1]) :=
  route_atom (n:=4) [3,1] [2,1,1] [3,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part31y31 : SomeSign (rowsShape [3,1]) (columnShape [3,1]) :=
  route_atom (n:=4) [3,1] [3,1] [2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32y11111 : SomeSign (rowsShape [3,2]) (columnShape [1,1,1,1,1]) :=
  route_atom (n:=5) [3,2] [1,1,1,1,1] [5] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part32y221 : SomeSign (rowsShape [3,2]) (columnShape [2,2,1]) :=
  route_atom (n:=5) [3,2] [2,2,1] [3,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part322y43 : SomeSign (rowsShape [3,2,2]) (columnShape [4,3]) :=
  route_atom (n:=7) [3,2,2] [4,3] [2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33311y722 : Both (rowsShape [3,3,3,1,1]) (columnShape [7,2,2]) :=
  dual (n:=11) [3,3,3,1,1] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4y1111 : SomeSign (rowsShape [4]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [4] [1,1,1,1] [4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part41y11111 : SomeSign (rowsShape [4,1]) (columnShape [1,1,1,1,1]) :=
  route_atom (n:=5) [4,1] [1,1,1,1,1] [5] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part41y221 : SomeSign (rowsShape [4,1]) (columnShape [2,2,1]) :=
  route_atom (n:=5) [4,1] [2,2,1] [3,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part41y311 : SomeSign (rowsShape [4,1]) (columnShape [3,1,1]) :=
  route_atom (n:=5) [4,1] [3,1,1] [3,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part411y33 : SomeSign (rowsShape [4,1,1]) (columnShape [3,3]) :=
  route_atom (n:=6) [4,1,1] [3,3] [2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part421y322 : Both (rowsShape [4,2,1]) (columnShape [3,2,2]) :=
  dual (n:=7) [4,2,1] [3,2,2] [3,3,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4211y53 : Both (rowsShape [4,2,1,1]) (columnShape [5,3]) :=
  dual (n:=8) [4,2,1,1] [5,3] [2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432y3222 : Both (rowsShape [4,3,2]) (columnShape [3,2,2,2]) :=
  dual (n:=9) [4,3,2] [3,2,2,2] [4,4,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y911 : SomeSign (rowsShape [4,3,2,2]) (columnShape [9,1,1]) :=
  route_atom (n:=11) [4,3,2,2] [9,1,1] [3,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y92 : Both (rowsShape [4,3,2,2]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,2,2] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433y64 : SomeSign (rowsShape [4,3,3]) (columnShape [6,4]) :=
  route_atom (n:=10) [4,3,3] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331ya1 : Both (rowsShape [4,3,3,1]) (columnShape [10,1]) :=
  dual (n:=11) [4,3,3,1] [10,1] [2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part441y522 : Both (rowsShape [4,4,1]) (columnShape [5,2,2]) :=
  dual (n:=9) [4,4,1] [5,2,2] [3,3,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y64 : SomeSign (rowsShape [4,4,2]) (columnShape [6,4]) :=
  route_atom (n:=10) [4,4,2] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421y83 : Both (rowsShape [4,4,2,1]) (columnShape [8,3]) :=
  dual (n:=11) [4,4,2,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421ya1 : SomeSign (rowsShape [4,4,2,1]) (columnShape [10,1]) :=
  route_atom (n:=11) [4,4,2,1] [10,1] [2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part443y65 : SomeSign (rowsShape [4,4,3]) (columnShape [6,5]) :=
  route_atom (n:=11) [4,4,3] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5y11111 : SomeSign (rowsShape [5]) (columnShape [1,1,1,1,1]) :=
  route_atom (n:=5) [5] [1,1,1,1,1] [5] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part521y422 : Both (rowsShape [5,2,1]) (columnShape [4,2,2]) :=
  dual (n:=8) [5,2,1] [4,2,2] [3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y522 : Both (rowsShape [5,3,1]) (columnShape [5,2,2]) :=
  dual (n:=9) [5,3,1] [5,2,2] [3,3,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5411y65 : Both (rowsShape [5,4,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [5,4,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part551y533 : Both (rowsShape [5,5,1]) (columnShape [5,3,3]) :=
  dual (n:=11) [5,5,1] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part551y533

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
