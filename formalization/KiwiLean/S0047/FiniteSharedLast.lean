import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part5552ya7 : SomeSign (rowsShape [5,5,5,2]) (columnShape [10,7]) :=
  route_atom (n:=17) [5,5,5,2] [10,7] [2,2,2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part643211y98 : Both (rowsShape [6,4,3,2,1,1]) (columnShape [9,8]) :=
  dual (n:=17) [6,4,3,2,1,1] [9,8] [2,2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6552y99 : Both (rowsShape [6,5,5,2]) (columnShape [9,9]) :=
  dual (n:=18) [6,5,5,2] [9,9] [2,2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part76311y99 : SomeSign (rowsShape [7,6,3,1,1]) (columnShape [9,9]) :=
  route_atom (n:=18) [7,6,3,1,1] [9,9] [2,2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part76311y99

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
