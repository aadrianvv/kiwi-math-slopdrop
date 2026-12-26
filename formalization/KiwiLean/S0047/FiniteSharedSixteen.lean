import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part444211y97 : SomeSign (rowsShape [4,4,4,2,1,1]) (columnShape [9,7]) :=
  route_atom (n:=16) [4,4,4,2,1,1] [9,7] [2,2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44431ye2 : Both (rowsShape [4,4,4,3,1]) (columnShape [14,2]) :=
  dual (n:=16) [4,4,4,3,1] [14,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543211y88 : Both (rowsShape [5,4,3,2,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [5,4,3,2,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5443ya6 : SomeSign (rowsShape [5,4,4,3]) (columnShape [10,6]) :=
  route_atom (n:=16) [5,4,4,3] [10,6] [2,2,2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55321y88 : Both (rowsShape [5,5,3,2,1]) (columnShape [8,8]) :=
  dual (n:=16) [5,5,3,2,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55321y97 : Both (rowsShape [5,5,3,2,1]) (columnShape [9,7]) :=
  dual (n:=16) [5,5,3,2,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63331ya6 : SomeSign (rowsShape [6,3,3,3,1]) (columnShape [10,6]) :=
  route_atom (n:=16) [6,3,3,3,1] [10,6] [2,2,2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65311y97 : Both (rowsShape [6,5,3,1,1]) (columnShape [9,7]) :=
  dual (n:=16) [6,5,3,1,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6532y88 : Both (rowsShape [6,5,3,2]) (columnShape [8,8]) :=
  dual (n:=16) [6,5,3,2] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6532y97 : Both (rowsShape [6,5,3,2]) (columnShape [9,7]) :=
  dual (n:=16) [6,5,3,2] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7531y97 : Both (rowsShape [7,5,3,1]) (columnShape [9,7]) :=
  dual (n:=16) [7,5,3,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part7531y97

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
