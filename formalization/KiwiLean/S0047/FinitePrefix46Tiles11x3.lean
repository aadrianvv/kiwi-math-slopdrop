import KiwiLean.S0047.FinitePiece27Low
import KiwiLean.S0047.FinitePiece32Low
import KiwiLean.S0047.FinitePiece33Mid
import KiwiLean.S0047.FinitePiece37Mid
import KiwiLean.S0047.FiniteSharedLow
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom533y533 : Both (rowsShape [5,3,3]) (columnShape [5,3,3]) :=
  dual (n:=11) [5,3,3] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=399168000) (b:=239500800) (by decide +kernel) (by decide) (by decide))

theorem atom533y65 : SomeSign (rowsShape [5,3,3]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part533y65

theorem atom533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part533y74

theorem atom5411y65 : Both (rowsShape [5,4,1,1]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part5411y65

theorem atom5411y74 : Both (rowsShape [5,4,1,1]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo.part5411y74

theorem atom542y65 : Both (rowsShape [5,4,2]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part542y65

theorem atom542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part542y74

theorem atom551y533 : Both (rowsShape [5,5,1]) (columnShape [5,3,3]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part551y533

theorem atom6311y65 : Both (rowsShape [6,3,1,1]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part6311y65

theorem atom632y65 : SomeSign (rowsShape [6,3,2]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part632y65


theorem atom731y533 : SomeSign (rowsShape [7,3,1]) (columnShape [5,3,3]) :=
  ordinary (n:=11) [7,3,1] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

#print axioms atom731y533
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
