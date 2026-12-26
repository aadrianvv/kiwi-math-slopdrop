import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part7211111y77 : Both (rowsShape [7,2,1,1,1,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [7,2,1,1,1,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=523069747200) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem part7211111y86 : Both (rowsShape [7,2,1,1,1,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [7,2,1,1,1,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=523069747200) (b:=871782912000) (by decide +kernel) (by decide) (by decide))

theorem part7211111y95 : Both (rowsShape [7,2,1,1,1,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [7,2,1,1,1,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1046139494400) (b:=697426329600) (by decide +kernel) (by decide) (by decide))

theorem part7211111ya4 : Both (rowsShape [7,2,1,1,1,1,1]) (columnShape [10,4]) :=
  dual (n:=14) [7,2,1,1,1,1,1] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=697426329600) (b:=1046139494400) (by decide +kernel) (by decide) (by decide))

#print axioms part7211111ya4
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
