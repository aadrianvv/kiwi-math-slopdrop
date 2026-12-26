import KiwiLean.S0047.FinitePieceTurnSupport
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.More43
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part3111y222 : SomeSign (rowsShape [3,1,1,1]) (columnShape [2,2,2]) :=
  route_atom (n:=6) [3,1,1,1] [2,2,2] [3,3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33211y622 : SomeSign (rowsShape [3,3,2,1,1]) (columnShape [6,2,2]) :=
  route_atom (n:=10) [3,3,2,1,1] [6,2,2] [3,3,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3322y4222 : Both (rowsShape [3,3,2,2]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [3,3,2,2] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y4222 : Both (rowsShape [3,3,3,1]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [3,3,3,1] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3331y442 : Both (rowsShape [3,3,3,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [3,3,3,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4221y333 : Both (rowsShape [4,2,2,1]) (columnShape [3,3,3]) :=
  dual (n:=9) [4,2,2,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44y422 : SomeSign (rowsShape [4,4]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [4,4] [4,2,2] [3,3,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4411y811 : SomeSign (rowsShape [4,4,1,1]) (columnShape [8,1,1]) :=
  route_atom (n:=10) [4,4,1,1] [8,1,1] [3,1,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part442y622 : SomeSign (rowsShape [4,4,2]) (columnShape [6,2,2]) :=
  route_atom (n:=10) [4,4,2] [6,2,2] [3,3,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52y322 : SomeSign (rowsShape [5,2]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [5,2] [3,2,2] [3,3,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y333 : Both (rowsShape [5,2,1,1]) (columnShape [3,3,3]) :=
  dual (n:=9) [5,2,1,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part522y333 : SomeSign (rowsShape [5,2,2]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [5,2,2] [3,3,3] [3,3,3] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5221y22222 : Both (rowsShape [5,2,2,1]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [5,2,2,1] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5221y622 : Both (rowsShape [5,2,2,1]) (columnShape [6,2,2]) :=
  dual (n:=10) [5,2,2,1] [6,2,2] [3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53y2222 : SomeSign (rowsShape [5,3]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [5,3] [2,2,2,2] [4,4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53y332 : SomeSign (rowsShape [5,3]) (columnShape [3,3,2]) :=
  route_atom (n:=8) [5,3] [3,3,2] [3,3,2] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53y422 : SomeSign (rowsShape [5,3]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [5,3] [4,2,2] [3,3,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part531y333 : SomeSign (rowsShape [5,3,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [5,3,1] [3,3,3] [3,3,3] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y4222 : Both (rowsShape [5,3,2]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [5,3,2] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y442 : Both (rowsShape [5,3,2]) (columnShape [4,4,2]) :=
  dual (n:=10) [5,3,2] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y622 : Both (rowsShape [5,3,2]) (columnShape [6,2,2]) :=
  dual (n:=10) [5,3,2] [6,2,2] [3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y22222 : Both (rowsShape [5,4,1]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [5,4,1] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y4222 : Both (rowsShape [5,4,1]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [5,4,1] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y442 : Both (rowsShape [5,4,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [5,4,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55322y11 : SomeSign (rowsShape [5,5,3,2,2]) (columnShape [17]) :=
  single_column (by decide) (by decide) (by decide)

theorem part62y2222 : SomeSign (rowsShape [6,2]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [6,2] [2,2,2,2] [4,4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y22222 : SomeSign (rowsShape [6,2,2]) (columnShape [2,2,2,2,2]) :=
  route_atom (n:=10) [6,2,2] [2,2,2,2,2] [5,5] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y4222 : Both (rowsShape [6,2,2]) (columnShape [4,2,2,2]) :=
  dual (n:=10) [6,2,2] [4,2,2,2] [4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y433 : Both (rowsShape [6,2,2]) (columnShape [4,3,3]) :=
  dual (n:=10) [6,2,2] [4,3,3] [3,3,3,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y622 : SomeSign (rowsShape [6,2,2]) (columnShape [6,2,2]) :=
  route_atom (n:=10) [6,2,2] [6,2,2] [3,3,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63y333 : SomeSign (rowsShape [6,3]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [6,3] [3,3,3] [3,3,3] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y433 : Both (rowsShape [6,3,1]) (columnShape [4,3,3]) :=
  dual (n:=10) [6,3,1] [4,3,3] [3,3,3,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part64y433 : SomeSign (rowsShape [6,4]) (columnShape [4,3,3]) :=
  route_atom (n:=10) [6,4] [4,3,3] [3,3,3,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part664322y17 : SomeSign (rowsShape [6,6,4,3,2,2]) (columnShape [23]) :=
  single_column (by decide) (by decide) (by decide)

theorem part7532211y15 : SomeSign (rowsShape [7,5,3,2,2,1,1]) (columnShape [21]) :=
  single_column (by decide) (by decide) (by decide)

theorem part7543211y17 : SomeSign (rowsShape [7,5,4,3,2,1,1]) (columnShape [23]) :=
  single_column (by decide) (by decide) (by decide)

theorem part7643221y19 : SomeSign (rowsShape [7,6,4,3,2,2,1]) (columnShape [25]) :=
  single_column (by decide) (by decide) (by decide)

#print axioms part7643221y19

end
end KiwiLean.S0047.FiniteCore.Pieces.More43
