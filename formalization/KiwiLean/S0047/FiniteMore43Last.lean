import KiwiLean.S0047.FinitePieceTurnSupport
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.More43
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part5422211y98 : SomeSign (rowsShape [5,4,2,2,2,1,1]) (columnShape [9,8]) :=
  route_atom (n:=17) [5,4,2,2,2,1,1] [9,8] [2,2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553221y99 : Both (rowsShape [5,5,3,2,2,1]) (columnShape [9,9]) :=
  dual (n:=18) [5,5,3,2,2,1] [9,9] [2,2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6422211y99 : SomeSign (rowsShape [6,4,2,2,2,1,1]) (columnShape [9,9]) :=
  route_atom (n:=18) [6,4,2,2,2,1,1] [9,9] [2,2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65321y98 : Both (rowsShape [6,5,3,2,1]) (columnShape [9,8]) :=
  dual (n:=17) [6,5,3,2,1] [9,8] [2,2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part653211y99 : SomeSign (rowsShape [6,5,3,2,1,1]) (columnShape [9,9]) :=
  route_atom (n:=18) [6,5,3,2,1,1] [9,9] [2,2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part733211y98 : Both (rowsShape [7,3,3,2,1,1]) (columnShape [9,8]) :=
  dual (n:=17) [7,3,3,2,1,1] [9,8] [2,2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part733211y98

end
end KiwiLean.S0047.FiniteCore.Pieces.More43
