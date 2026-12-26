import KiwiLean.S0047.FinitePieceTurnSupport

namespace KiwiLean.S0047.FiniteCore.Pieces.More41
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part44311yb2 : SomeSign (rowsShape [4,4,3,1,1]) (columnShape [11,2]) :=
  route_atom (n:=13) [4,4,3,1,1] [11,2] [2,2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4441y94 : SomeSign (rowsShape [4,4,4,1]) (columnShape [9,4]) :=
  route_atom (n:=13) [4,4,4,1] [9,4] [2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4444ye2 : SomeSign (rowsShape [4,4,4,4]) (columnShape [14,2]) :=
  route_atom (n:=16) [4,4,4,4] [14,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441ya4 : SomeSign (rowsShape [5,4,4,1]) (columnShape [10,4]) :=
  route_atom (n:=14) [5,4,4,1] [10,4] [2,2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55111y922 : Both (rowsShape [5,5,1,1,1]) (columnShape [9,2,2]) :=
  dual (n:=13) [5,5,1,1,1] [9,2,2] [3,3,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y7222 : Both (rowsShape [5,5,3]) (columnShape [7,2,2,2]) :=
  dual (n:=13) [5,5,3] [7,2,2,2] [4,4,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part642111yd2 : Both (rowsShape [6,4,2,1,1,1]) (columnShape [13,2]) :=
  dual (n:=15) [6,4,2,1,1,1] [13,2] [2,2,1,1,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65211yb22 : Both (rowsShape [6,5,2,1,1]) (columnShape [11,2,2]) :=
  dual (n:=15) [6,5,2,1,1] [11,2,2] [3,3,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part732111yd2 : SomeSign (rowsShape [7,3,2,1,1,1]) (columnShape [13,2]) :=
  route_atom (n:=15) [7,3,2,1,1,1] [13,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part742111ye2 : SomeSign (rowsShape [7,4,2,1,1,1]) (columnShape [14,2]) :=
  route_atom (n:=16) [7,4,2,1,1,1] [14,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part742111ye2

end
end KiwiLean.S0047.FiniteCore.Pieces.More41
