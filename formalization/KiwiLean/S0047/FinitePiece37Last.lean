import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part6432111y99 : Both (rowsShape [6,4,3,2,1,1,1]) (columnShape [9,9]) :=
  dual (n:=18) [6,4,3,2,1,1,1] [9,9] [2,2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part733211y98 : SomeSign (rowsShape [7,3,3,2,1,1]) (columnShape [9,8]) :=
  route_atom (n:=17) [7,3,3,2,1,1] [9,8] [2,2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part733311y99 : Both (rowsShape [7,3,3,3,1,1]) (columnShape [9,9]) :=
  dual (n:=18) [7,3,3,3,1,1] [9,9] [2,2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part6432111y99

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
