import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part332111y722 : Both (rowsShape [3,3,2,1,1,1]) (columnShape [7,2,2]) :=
  dual (n:=11) [3,3,2,1,1,1] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=79833600) (by decide +kernel) (by decide) (by decide))

theorem part422111y65 : Both (rowsShape [4,2,2,1,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [4,2,2,1,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=79833600) (by decide +kernel) (by decide) (by decide))

theorem part422111y74 : Both (rowsShape [4,2,2,1,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [4,2,2,1,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=79833600) (by decide +kernel) (by decide) (by decide))

theorem part43211y92 : Both (rowsShape [4,3,2,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=159667200) (b:=239500800) (by decide +kernel) (by decide) (by decide))

theorem part4322y92 : Both (rowsShape [4,3,2,2]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,2,2] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=79833600) (b:=159667200) (by decide +kernel) (by decide) (by decide))

#print axioms part4322y92
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
