import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part65421y99 : Both (rowsShape [6,5,4,2,1]) (columnShape [9,9]) :=
  dual (n:=18) [6,5,4,2,1] [9,9] [2,2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part743211y99 : Both (rowsShape [7,4,3,2,1,1]) (columnShape [9,9]) :=
  dual (n:=18) [7,4,3,2,1,1] [9,9] [2,2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part743211y99
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
