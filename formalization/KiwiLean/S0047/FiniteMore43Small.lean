import KiwiLean.S0047.FinitePieceTurnSupport
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.More43
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part3333y642 : Both (rowsShape [3,3,3,3]) (columnShape [6,4,2]) :=
  dual (n:=12) [3,3,3,3] [6,4,2] [3,3,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42221y722 : Both (rowsShape [4,2,2,2,1]) (columnShape [7,2,2]) :=
  dual (n:=11) [4,2,2,2,1] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221ya2 : SomeSign (rowsShape [4,3,2,2,1]) (columnShape [10,2]) :=
  route_atom (n:=12) [4,3,2,2,1] [10,2] [2,2,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332y93 : SomeSign (rowsShape [4,3,3,2]) (columnShape [9,3]) :=
  route_atom (n:=12) [4,3,3,2] [9,3] [2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332ya11 : SomeSign (rowsShape [4,3,3,2]) (columnShape [10,1,1]) :=
  route_atom (n:=12) [4,3,3,2] [10,1,1] [3,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421y74 : SomeSign (rowsShape [4,4,2,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,4,2,1] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421y911 : SomeSign (rowsShape [4,4,2,1]) (columnShape [9,1,1]) :=
  route_atom (n:=11) [4,4,2,1] [9,1,1] [3,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y222222 : Both (rowsShape [4,4,2,1,1]) (columnShape [2,2,2,2,2,2]) :=
  dual (n:=12) [4,4,2,1,1] [2,2,2,2,2,2] [6,6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y444 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [4,4,4]) :=
  route_atom (n:=12) [4,4,2,1,1] [4,4,4] [3,3,3,3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y6222 : Both (rowsShape [4,4,2,1,1]) (columnShape [6,2,2,2]) :=
  dual (n:=12) [4,4,2,1,1] [6,2,2,2] [4,4,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y642 : Both (rowsShape [4,4,2,1,1]) (columnShape [6,4,2]) :=
  dual (n:=12) [4,4,2,1,1] [6,4,2] [3,3,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y822 : Both (rowsShape [4,4,2,1,1]) (columnShape [8,2,2]) :=
  dual (n:=12) [4,4,2,1,1] [8,2,2] [3,3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y84 : Both (rowsShape [4,4,2,1,1]) (columnShape [8,4]) :=
  dual (n:=12) [4,4,2,1,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4431ya11 : SomeSign (rowsShape [4,4,3,1]) (columnShape [10,1,1]) :=
  route_atom (n:=12) [4,4,3,1] [10,1,1] [3,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part521111y92 : SomeSign (rowsShape [5,2,1,1,1,1]) (columnShape [9,2]) :=
  route_atom (n:=11) [5,2,1,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5222y74 : Both (rowsShape [5,2,2,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,2,2,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111y911 : Both (rowsShape [5,3,1,1,1]) (columnShape [9,1,1]) :=
  dual (n:=11) [5,3,1,1,1] [9,1,1] [3,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111ya1 : SomeSign (rowsShape [5,3,1,1,1]) (columnShape [10,1]) :=
  route_atom (n:=11) [5,3,1,1,1] [10,1] [2,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y93 : Both (rowsShape [5,3,2,1,1]) (columnShape [9,3]) :=
  dual (n:=12) [5,3,2,1,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211yb1 : Both (rowsShape [5,3,2,1,1]) (columnShape [11,1]) :=
  dual (n:=12) [5,3,2,1,1] [11,1] [2,1,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5322y444 : Both (rowsShape [5,3,2,2]) (columnShape [4,4,4]) :=
  dual (n:=12) [5,3,2,2] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5322y93 : Both (rowsShape [5,3,2,2]) (columnShape [9,3]) :=
  dual (n:=12) [5,3,2,2] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5322ya2 : Both (rowsShape [5,3,2,2]) (columnShape [10,2]) :=
  dual (n:=12) [5,3,2,2] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y722 : Both (rowsShape [5,3,3]) (columnShape [7,2,2]) :=
  dual (n:=11) [5,3,3] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54111y93 : SomeSign (rowsShape [5,4,1,1,1]) (columnShape [9,3]) :=
  route_atom (n:=12) [5,4,1,1,1] [9,3] [2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y443 : Both (rowsShape [5,4,2]) (columnShape [4,4,3]) :=
  dual (n:=11) [5,4,2] [4,4,3] [3,3,3,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y6222 : Both (rowsShape [5,4,2,1]) (columnShape [6,2,2,2]) :=
  dual (n:=12) [5,4,2,1] [6,2,2,2] [4,4,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y93 : Both (rowsShape [5,4,2,1]) (columnShape [9,3]) :=
  dual (n:=12) [5,4,2,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5511y42222 : Both (rowsShape [5,5,1,1]) (columnShape [4,2,2,2,2]) :=
  dual (n:=12) [5,5,1,1] [4,2,2,2,2] [5,5,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5511y4422 : Both (rowsShape [5,5,1,1]) (columnShape [4,4,2,2]) :=
  dual (n:=12) [5,5,1,1] [4,4,2,2] [4,4,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5511y6222 : Both (rowsShape [5,5,1,1]) (columnShape [6,2,2,2]) :=
  dual (n:=12) [5,5,1,1] [6,2,2,2] [4,4,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y444 : Both (rowsShape [5,5,2]) (columnShape [4,4,4]) :=
  dual (n:=12) [5,5,2] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632y533 : Both (rowsShape [6,3,2]) (columnShape [5,3,3]) :=
  dual (n:=11) [6,3,2] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y822 : Both (rowsShape [6,3,2,1]) (columnShape [8,2,2]) :=
  dual (n:=12) [6,3,2,1] [8,2,2] [3,3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y84 : SomeSign (rowsShape [6,3,2,1]) (columnShape [8,4]) :=
  route_atom (n:=12) [6,3,2,1] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y93 : Both (rowsShape [6,3,2,1]) (columnShape [9,3]) :=
  dual (n:=12) [6,3,2,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part642y222222 : Both (rowsShape [6,4,2]) (columnShape [2,2,2,2,2,2]) :=
  dual (n:=12) [6,4,2] [2,2,2,2,2,2] [6,6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part651y444 : SomeSign (rowsShape [6,5,1]) (columnShape [4,4,4]) :=
  route_atom (n:=12) [6,5,1] [4,4,4] [3,3,3,3] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part651y6222 : Both (rowsShape [6,5,1]) (columnShape [6,2,2,2]) :=
  dual (n:=12) [6,5,1] [6,2,2,2] [4,4,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part651y642 : Both (rowsShape [6,5,1]) (columnShape [6,4,2]) :=
  dual (n:=12) [6,5,1] [6,4,2] [3,3,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part741y444 : SomeSign (rowsShape [7,4,1]) (columnShape [4,4,4]) :=
  route_atom (n:=12) [7,4,1] [4,4,4] [3,3,3,3] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part741y444

end
end KiwiLean.S0047.FiniteCore.Pieces.More43
