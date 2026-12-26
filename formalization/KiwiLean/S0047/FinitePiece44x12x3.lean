import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part6321y75 : Both (rowsShape [6,3,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,3,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=3832012800) (b:=5748019200) (by decide +kernel) (by decide) (by decide))

theorem part6321y84 : Both (rowsShape [6,3,2,1]) (columnShape [8,4]) :=
  dual (n:=12) [6,3,2,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=3832012800) (b:=2874009600) (by decide +kernel) (by decide) (by decide))

theorem part711111y75 : SomeSign (rowsShape [7,1,1,1,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [7,1,1,1,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part711111ya2 : SomeSign (rowsShape [7,1,1,1,1,1]) (columnShape [10,2]) :=
  route_atom (n:=12) [7,1,1,1,1,1] [10,2] [2,2,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part711111ya2
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
