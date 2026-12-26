import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part33321y822 : Both (rowsShape [3,3,3,2,1]) (columnShape [8,2,2]) :=
  dual (n:=12) [3,3,3,2,1] [8,2,2] [3,3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y93 : Both (rowsShape [4,3,2,2,1]) (columnShape [9,3]) :=
  dual (n:=12) [4,3,2,2,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y444 : Both (rowsShape [4,3,3,1,1]) (columnShape [4,4,4]) :=
  dual (n:=12) [4,3,3,1,1] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y66 : Both (rowsShape [4,3,3,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,3,3,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y84 : Both (rowsShape [4,3,3,1,1]) (columnShape [8,4]) :=
  dual (n:=12) [4,3,3,1,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332ya2 : Both (rowsShape [4,3,3,2]) (columnShape [10,2]) :=
  dual (n:=12) [4,3,3,2] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332yb1 : SomeSign (rowsShape [4,3,3,2]) (columnShape [11,1]) :=
  route_atom (n:=12) [4,3,3,2] [11,1] [2,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y75 : Both (rowsShape [4,4,2,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [4,4,2,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211ya2 : Both (rowsShape [4,4,2,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,4,2,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422ya2 : SomeSign (rowsShape [4,4,2,2]) (columnShape [10,2]) :=
  route_atom (n:=12) [4,4,2,2] [10,2] [2,2,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4431y93 : SomeSign (rowsShape [4,4,3,1]) (columnShape [9,3]) :=
  route_atom (n:=12) [4,4,3,1] [9,3] [2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4431ya2 : Both (rowsShape [4,4,3,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,4,3,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y444 : Both (rowsShape [5,3,2,1,1]) (columnShape [4,4,4]) :=
  dual (n:=12) [5,3,2,1,1] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y93 : SomeSign (rowsShape [5,3,2,1,1]) (columnShape [9,3]) :=
  route_atom (n:=12) [5,3,2,1,1] [9,3] [2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211ya2 : Both (rowsShape [5,3,2,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [5,3,2,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y444 : Both (rowsShape [5,3,3,1]) (columnShape [4,4,4]) :=
  dual (n:=12) [5,3,3,1] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331ya2 : SomeSign (rowsShape [5,3,3,1]) (columnShape [10,2]) :=
  route_atom (n:=12) [5,3,3,1] [10,2] [2,2,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y66 : Both (rowsShape [5,4,2,1]) (columnShape [6,6]) :=
  dual (n:=12) [5,4,2,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y75 : Both (rowsShape [5,4,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,4,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y84 : Both (rowsShape [5,4,2,1]) (columnShape [8,4]) :=
  dual (n:=12) [5,4,2,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5511y66 : SomeSign (rowsShape [5,5,1,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [5,5,1,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5511y822 : SomeSign (rowsShape [5,5,1,1]) (columnShape [8,2,2]) :=
  route_atom (n:=12) [5,5,1,1] [8,2,2] [3,3,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y732 : Both (rowsShape [5,5,2]) (columnShape [7,3,2]) :=
  dual (n:=12) [5,5,2] [7,3,2] [3,3,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y444 : Both (rowsShape [6,3,2,1]) (columnShape [4,4,4]) :=
  dual (n:=12) [6,3,2,1] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y66 : Both (rowsShape [6,3,2,1]) (columnShape [6,6]) :=
  dual (n:=12) [6,3,2,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633y66 : SomeSign (rowsShape [6,3,3]) (columnShape [6,6]) :=
  route_atom (n:=12) [6,3,3] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6411y66 : SomeSign (rowsShape [6,4,1,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [6,4,1,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6411y822 : Both (rowsShape [6,4,1,1]) (columnShape [8,2,2]) :=
  dual (n:=12) [6,4,1,1] [8,2,2] [3,3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part651y552 : Both (rowsShape [6,5,1]) (columnShape [5,5,2]) :=
  dual (n:=12) [6,5,1] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part651y552

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
