import KiwiLean.S0047.FinitePieceTurnSupport

namespace KiwiLean.S0047.FiniteCore.Pieces.More41
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part7555511y176 : SomeSign (rowsShape [7,5,5,5,5,1,1]) (columnShape [23,6]) := by
  apply turn_support (d:=[2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact row_support (d:=[7,5,5,5,5,1,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem part7555511y1a3 : SomeSign (rowsShape [7,5,5,5,5,1,1]) (columnShape [26,3]) := by
  apply turn_support (d:=[2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact row_support (d:=[7,5,5,5,5,1,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem part7555511y1b2 : SomeSign (rowsShape [7,5,5,5,5,1,1]) (columnShape [27,2]) := by
  apply turn_support (d:=[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact row_support (d:=[7,5,5,5,5,1,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms part7555511y1b2

end
end KiwiLean.S0047.FiniteCore.Pieces.More41
