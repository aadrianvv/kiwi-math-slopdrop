import KiwiLean.S0047.FinitePieceTurnSupport
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.More43
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part443211y87 : Both (rowsShape [4,4,3,2,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [4,4,3,2,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part443211y96 : SomeSign (rowsShape [4,4,3,2,1,1]) (columnShape [9,6]) :=
  route_atom (n:=15) [4,4,3,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542211y96 : SomeSign (rowsShape [5,4,2,2,1,1]) (columnShape [9,6]) :=
  route_atom (n:=15) [5,4,2,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54222ya5 : Both (rowsShape [5,4,2,2,2]) (columnShape [10,5]) :=
  dual (n:=15) [5,4,2,2,2] [10,5] [2,2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54321y87 : Both (rowsShape [5,4,3,2,1]) (columnShape [8,7]) :=
  dual (n:=15) [5,4,3,2,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543211y97 : SomeSign (rowsShape [5,4,3,2,1,1]) (columnShape [9,7]) :=
  route_atom (n:=16) [5,4,3,2,1,1] [9,7] [2,2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54411yb4 : Both (rowsShape [5,4,4,1,1]) (columnShape [11,4]) :=
  dual (n:=15) [5,4,4,1,1] [11,4] [2,2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5442y96 : Both (rowsShape [5,4,4,2]) (columnShape [9,6]) :=
  dual (n:=15) [5,4,4,2] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5442ya5 : SomeSign (rowsShape [5,4,4,2]) (columnShape [10,5]) :=
  route_atom (n:=15) [5,4,4,2] [10,5] [2,2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5443y97 : SomeSign (rowsShape [5,4,4,3]) (columnShape [9,7]) :=
  route_atom (n:=16) [5,4,4,3] [9,7] [2,2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55221ya5 : Both (rowsShape [5,5,2,2,1]) (columnShape [10,5]) :=
  dual (n:=15) [5,5,2,2,1] [10,5] [2,2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632221y88 : SomeSign (rowsShape [6,3,2,2,2,1]) (columnShape [8,8]) :=
  route_atom (n:=16) [6,3,2,2,2,1] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633211y97 : Both (rowsShape [6,3,3,2,1,1]) (columnShape [9,7]) :=
  dual (n:=16) [6,3,3,2,1,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421111y88 : Both (rowsShape [6,4,2,1,1,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [6,4,2,1,1,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421111y97 : Both (rowsShape [6,4,2,1,1,1,1]) (columnShape [9,7]) :=
  dual (n:=16) [6,4,2,1,1,1,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part642211y97 : Both (rowsShape [6,4,2,2,1,1]) (columnShape [9,7]) :=
  dual (n:=16) [6,4,2,2,1,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part642211y97

end
end KiwiLean.S0047.FiniteCore.Pieces.More43
