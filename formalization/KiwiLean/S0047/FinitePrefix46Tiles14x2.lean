import KiwiLean.S0047.FiniteSharedFourteen
import KiwiLean.S0047.FinitePiece35Upper
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom5531y77 : Both (rowsShape [5,5,3,1]) (columnShape [7,7]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,3,2,2] [5,5,3,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive.part43322y77 q).source_transpose

theorem atom5531y833 : Both (rowsShape [5,5,3,1]) (columnShape [8,3,3]) :=
  dual (n:=14) [5,5,3,1] [8,3,3] [3,3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=3487131648000) (b:=4881984307200) (by decide +kernel) (by decide) (by decide))

theorem atom5531y86 : Both (rowsShape [5,5,3,1]) (columnShape [8,6]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part5531y86

theorem atom5531y932 : Both (rowsShape [5,5,3,1]) (columnShape [9,3,2]) :=
  dual (n:=14) [5,5,3,1] [9,3,2] [3,3,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2964061900800) (b:=3312775065600) (by decide +kernel) (by decide) (by decide))


theorem atom5531yb3 : SomeSign (rowsShape [5,5,3,1]) (columnShape [11,3]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part5531yb3

theorem atom554y554 : Both (rowsShape [5,5,4]) (columnShape [5,5,4]) :=
  dual (n:=14) [5,5,4] [5,5,4] [3,3,3,3,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=174356582400) (b:=174356582400) (by decide +kernel) (by decide) (by decide))

theorem atom554y752 : Both (rowsShape [5,5,4]) (columnShape [7,5,2]) :=
  dual (n:=14) [5,5,4] [7,5,2] [3,3,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=523069747200) (b:=523069747200) (by decide +kernel) (by decide) (by decide))

theorem atom632111ye : SomeSign (rowsShape [6,3,2,1,1,1]) (columnShape [14]) :=
  single_column (by decide) (by decide) (by decide +kernel)

#print axioms atom632111ye
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
