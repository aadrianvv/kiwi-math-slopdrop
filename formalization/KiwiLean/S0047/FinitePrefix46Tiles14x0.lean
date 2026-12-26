import KiwiLean.S0047.FiniteSharedFourteen
import KiwiLean.S0047.FinitePiece32Upper
import KiwiLean.S0047.FinitePiece44x14x1
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom443111ya4 : Both (rowsShape [4,4,3,1,1,1]) (columnShape [10,4]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part443111ya4

theorem atom53321y77 : Both (rowsShape [5,3,3,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,3,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2440992153600) (b:=1220496076800) (by decide +kernel) (by decide) (by decide))

theorem atom542111y77 : SomeSign (rowsShape [5,4,2,1,1,1]) (columnShape [7,7]) := ⟨true,KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo.part542111y77 true⟩

theorem atom542111y95 : Both (rowsShape [5,4,2,1,1,1]) (columnShape [9,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [6,3,2,2,1] [5,4,2,1,1,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.FortyFour.part63221y95 q).source_transpose


theorem atom54221ye : SomeSign (rowsShape [5,4,2,2,1]) (columnShape [14]) :=
  single_column (by decide) (by decide) (by decide +kernel)

theorem atom5432y77 : Both (rowsShape [5,4,3,2]) (columnShape [7,7]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part5432y77

theorem atom55211ya4 : Both (rowsShape [5,5,2,1,1]) (columnShape [10,4]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part55211ya4

theorem atom5531y5333 : Both (rowsShape [5,5,3,1]) (columnShape [5,3,3,3]) :=
  dual (n:=14) [5,5,3,1] [5,3,3,3] [4,4,4,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=8892185702400) (b:=10461394944000) (by decide +kernel) (by decide) (by decide))

#print axioms atom5531y5333
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
