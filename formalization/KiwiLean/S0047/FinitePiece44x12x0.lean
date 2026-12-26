import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part43221ya2 : Both (rowsShape [4,3,2,2,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,3,2,2,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part43311ya2 : Both (rowsShape [4,3,3,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,3,3,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem part44211y66 : Both (rowsShape [4,4,2,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=4790016000) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part44211ya2 : Both (rowsShape [4,4,2,1,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,4,2,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem part444y66 : SomeSign (rowsShape [4,4,4]) (columnShape [6,6]) :=
  route_atom (n:=12) [4,4,4] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part444y66
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
