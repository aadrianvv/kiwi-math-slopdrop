import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part532111y85 : Both (rowsShape [5,3,2,1,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [5,3,2,1,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=224172748800) (b:=261534873600) (by decide +kernel) (by decide) (by decide))

theorem part532111y94 : Both (rowsShape [5,3,2,1,1,1]) (columnShape [9,4]) :=
  dual (n:=13) [5,3,2,1,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=199264665600) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem part532111ya3 : Both (rowsShape [5,3,2,1,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [5,3,2,1,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=74724249600) (b:=112086374400) (by decide +kernel) (by decide) (by decide))

theorem part6211111y76 : Both (rowsShape [6,2,1,1,1,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [6,2,1,1,1,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=24908083200) (b:=24908083200) (by decide +kernel) (by decide) (by decide))

theorem part6211111y85 : Both (rowsShape [6,2,1,1,1,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [6,2,1,1,1,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=37362124800) (b:=37362124800) (by decide +kernel) (by decide) (by decide))

#print axioms part6211111y85
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
