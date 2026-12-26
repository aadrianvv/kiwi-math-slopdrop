import KiwiLean.S0047.FinitePieceTurnSupport

namespace KiwiLean.S0047.FiniteCore.Pieces.More41
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part322y322 : SomeSign (rowsShape [3,2,2]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [3,2,2] [3,2,2] [3,3,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311ya2 : Both (rowsShape [4,3,3,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,3,3,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4431yb1 : SomeSign (rowsShape [4,4,3,1]) (columnShape [11,1]) :=
  route_atom (n:=12) [4,4,3,1] [11,1] [2,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5111y2222 : SomeSign (rowsShape [5,1,1,1]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [5,1,1,1] [2,2,2,2] [4,4] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5211y522 : SomeSign (rowsShape [5,2,1,1]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [5,2,1,1] [5,2,2] [3,3,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y22222 : Both (rowsShape [5,3,2]) (columnShape [2,2,2,2,2]) :=
  dual (n:=10) [5,3,2] [2,2,2,2,2] [5,5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331ya2 : Both (rowsShape [5,3,3,1]) (columnShape [10,2]) :=
  dual (n:=12) [5,3,3,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y93 : SomeSign (rowsShape [5,4,2,1]) (columnShape [9,3]) :=
  route_atom (n:=12) [5,4,2,1] [9,3] [2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5511y732 : Both (rowsShape [5,5,1,1]) (columnShape [7,3,2]) :=
  dual (n:=12) [5,5,1,1] [7,3,2] [3,3,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y622 : Both (rowsShape [6,2,1,1]) (columnShape [6,2,2]) :=
  dual (n:=10) [6,2,1,1] [6,2,2] [3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part62111y92 : Both (rowsShape [6,2,1,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [6,2,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63111ya2 : Both (rowsShape [6,3,1,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [6,3,1,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part63111ya2

end
end KiwiLean.S0047.FiniteCore.Pieces.More41
