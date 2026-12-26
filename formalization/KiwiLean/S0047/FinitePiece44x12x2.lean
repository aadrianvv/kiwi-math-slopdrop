import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part5421ya2 : Both (rowsShape [5,4,2,1]) (columnShape [10,2]) :=
  dual (n:=12) [5,4,2,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part543y84 : Both (rowsShape [5,4,3]) (columnShape [8,4]) :=
  dual (n:=12) [5,4,3] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part621111ya2 : Both (rowsShape [6,2,1,1,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [6,2,1,1,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2874009600) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem part63111y75 : Both (rowsShape [6,3,1,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,3,1,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2874009600) (b:=4790016000) (by decide +kernel) (by decide) (by decide))

theorem part63111y84 : Both (rowsShape [6,3,1,1,1]) (columnShape [8,4]) :=
  dual (n:=12) [6,3,1,1,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=4790016000) (b:=2874009600) (by decide +kernel) (by decide) (by decide))

#print axioms part63111y84
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
