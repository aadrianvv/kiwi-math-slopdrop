import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part5522y77 : Both (rowsShape [5,5,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=697426329600) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem part5522y95 : Both (rowsShape [5,5,2,2]) (columnShape [9,5]) :=
  dual (n:=14) [5,5,2,2] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=697426329600) (b:=523069747200) (by decide +kernel) (by decide) (by decide))

theorem part554y77 : SomeSign (rowsShape [5,5,4]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,5,4] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63221y77 : Both (rowsShape [6,3,2,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,3,2,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2266635571200) (b:=1046139494400) (by decide +kernel) (by decide) (by decide))

theorem part63221y95 : Both (rowsShape [6,3,2,2,1]) (columnShape [9,5]) :=
  dual (n:=14) [6,3,2,2,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=4010201395200) (b:=3487131648000) (by decide +kernel) (by decide) (by decide))

#print axioms part63221y95
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
