import KiwiLean.S0047.FinitePieceTurnSupport
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.More43
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part52y331 : SomeSign (rowsShape [5,2]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [5,2] [3,3,1] [3,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7655521y1b22 : SomeSign (rowsShape [7,6,5,5,5,2,1]) (columnShape [27,2,2]) := by
  apply turn_support (d:=[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact single part52y331
    (row_support (u:=[7,6,5,5,1]) (c:=[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (d:=[5,4,4,4,4,2,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (Or.inl (by decide)) (by decide)

#print axioms part7655521y1b22

end
end KiwiLean.S0047.FiniteCore.Pieces.More43
