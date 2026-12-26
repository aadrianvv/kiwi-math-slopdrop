import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part443111y77 : Both (rowsShape [4,4,3,1,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [4,4,3,1,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=697426329600) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem part44411ya4 : Both (rowsShape [4,4,4,1,1]) (columnShape [10,4]) :=
  dual (n:=14) [4,4,4,1,1] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=174356582400) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem part532211y77 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,2,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2266635571200) (b:=1220496076800) (by decide +kernel) (by decide) (by decide))

theorem part532211y86 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,3,2,2,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=3138418483200) (b:=4184557977600) (by decide +kernel) (by decide) (by decide))

theorem part532211y95 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [5,3,2,2,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=3835844812800) (b:=3312775065600) (by decide +kernel) (by decide) (by decide))

#print axioms part532211y95
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
