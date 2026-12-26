import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom6422y77 : Both (rowsShape [6,4,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [6,4,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1046139494400) (b:=348713164800) (by decide +kernel) (by decide) (by decide))

theorem atom6422y86 : Both (rowsShape [6,4,2,2]) (columnShape [8,6]) :=
  dual (n:=14) [6,4,2,2] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=697426329600) (b:=1220496076800) (by decide +kernel) (by decide) (by decide))

theorem atom6422y95 : Both (rowsShape [6,4,2,2]) (columnShape [9,5]) :=
  dual (n:=14) [6,4,2,2] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1220496076800) (b:=1046139494400) (by decide +kernel) (by decide) (by decide))

theorem atom6422ya4 : Both (rowsShape [6,4,2,2]) (columnShape [10,4]) :=
  dual (n:=14) [6,4,2,2] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=348713164800) (b:=523069747200) (by decide +kernel) (by decide) (by decide))


theorem atom72221ya4 : SomeSign (rowsShape [7,2,2,2,1]) (columnShape [10,4]) :=
  ordinary (n:=14) [7,2,2,2,1] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

#print axioms atom72221ya4
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
