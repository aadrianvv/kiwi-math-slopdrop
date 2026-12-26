import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part522111ya2 : Both (rowsShape [5,2,2,1,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [5,2,2,1,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part53211ya2 : Both (rowsShape [5,3,2,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [5,3,2,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=4790016000) (b:=4790016000) (by decide +kernel) (by decide) (by decide))

theorem part5322ya2 : Both (rowsShape [5,3,2,2]) (columnShape [10,2]) :=
  dual (n:=12) [5,3,2,2] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part5421y66 : Both (rowsShape [5,4,2,1]) (columnShape [6,6]) :=
  dual (n:=12) [5,4,2,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=6706022400) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem part5421y93 : Both (rowsShape [5,4,2,1]) (columnShape [9,3]) :=
  dual (n:=12) [5,4,2,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=3832012800) (b:=3832012800) (by decide +kernel) (by decide) (by decide))

#print axioms part5421y93
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
