import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part6211111y94 : Both (rowsShape [6,2,1,1,1,1,1]) (columnShape [9,4]) :=
  dual (n:=13) [6,2,1,1,1,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=37362124800) (b:=37362124800) (by decide +kernel) (by decide) (by decide))

theorem part6211111ya3 : Both (rowsShape [6,2,1,1,1,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [6,2,1,1,1,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=24908083200) (b:=37362124800) (by decide +kernel) (by decide) (by decide))

theorem part63211y94 : Both (rowsShape [6,3,2,1,1]) (columnShape [9,4]) :=
  dual (n:=13) [6,3,2,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=199264665600) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem part6421y85 : Both (rowsShape [6,4,2,1]) (columnShape [8,5]) :=
  dual (n:=13) [6,4,2,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=49816166400) (b:=74724249600) (by decide +kernel) (by decide) (by decide))

#print axioms part6421y85
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
