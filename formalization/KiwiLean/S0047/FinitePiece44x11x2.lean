import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part62111y83 : Both (rowsShape [6,2,1,1,1]) (columnShape [8,3]) :=
  dual (n:=11) [6,2,1,1,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=239500800) (b:=159667200) (by decide +kernel) (by decide) (by decide))

theorem part62111y92 : Both (rowsShape [6,2,1,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [6,2,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=159667200) (by decide +kernel) (by decide) (by decide))

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=79833600) (by decide +kernel) (by decide) (by decide))

#print axioms part6311y74
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
