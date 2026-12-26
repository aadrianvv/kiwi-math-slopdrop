import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part4421y92 : Both (rowsShape [4,4,2,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,4,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=159667200) (by decide +kernel) (by decide) (by decide))

theorem part521111y92 : Both (rowsShape [5,2,1,1,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,2,1,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=159667200) (by decide +kernel) (by decide) (by decide))

theorem part52211y92 : Both (rowsShape [5,2,2,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,2,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=159667200) (by decide +kernel) (by decide) (by decide))

theorem part5321y92 : Both (rowsShape [5,3,2,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,3,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=159667200) (b:=239500800) (by decide +kernel) (by decide) (by decide))

theorem part62111y74 : Both (rowsShape [6,2,1,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,2,1,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=239500800) (b:=239500800) (by decide +kernel) (by decide) (by decide))

#print axioms part62111y74
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
