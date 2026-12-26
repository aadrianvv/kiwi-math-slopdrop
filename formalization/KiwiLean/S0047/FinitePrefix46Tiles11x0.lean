import KiwiLean.S0047.FinitePiece29Mid
import KiwiLean.S0047.FinitePiece31Mid
import KiwiLean.S0047.FinitePiece32Low
import KiwiLean.S0047.FinitePiece33Mid
import KiwiLean.S0047.FinitePiece34Mid
import KiwiLean.S0047.FinitePiece35Mid
import KiwiLean.S0047.FinitePiece37Mid
import KiwiLean.S0047.FiniteSharedLow
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom33221y65 : Both (rowsShape [3,3,2,2,1]) (columnShape [6,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,4,2] [3,3,2,2,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part542y65 q).source_transpose

theorem atom33221y74 : Both (rowsShape [3,3,2,2,1]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part33221y74

theorem atom42221y65 : Both (rowsShape [4,2,2,2,1]) (columnShape [6,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,4,1,1] [4,2,2,2,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.Shared.part5411y65 q).source_transpose

theorem atom43211y65 : Both (rowsShape [4,3,2,1,1]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part43211y65

theorem atom43211y74 : Both (rowsShape [4,3,2,1,1]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43211y74

theorem atom43211y83 : Both (rowsShape [4,3,2,1,1]) (columnShape [8,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43211y83

theorem atom4322y65 : Both (rowsShape [4,3,2,2]) (columnShape [6,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,4,2,1] [4,3,2,2]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part4421y65 q).source_transpose

theorem atom4322y74 : Both (rowsShape [4,3,2,2]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.part4322y74

theorem atom4322y83 : Both (rowsShape [4,3,2,2]) (columnShape [8,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part4322y83

theorem atom4331y65 : Both (rowsShape [4,3,3,1]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part4331y65


theorem atom4331y74 : Both (rowsShape [4,3,3,1]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part4331y74

theorem atom4331y83 : Both (rowsShape [4,3,3,1]) (columnShape [8,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part4331y83

theorem atom4331y92 : Both (rowsShape [4,3,3,1]) (columnShape [9,2]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part4331y92

theorem atom4331ya1 : Both (rowsShape [4,3,3,1]) (columnShape [10,1]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part4331ya1

theorem atom4331yb : SomeSign (rowsShape [4,3,3,1]) (columnShape [11]) :=
  single_column (by decide) (by decide) (by decide +kernel)

theorem atom44111y65 : SomeSign (rowsShape [4,4,1,1,1]) (columnShape [6,5]) :=
  ordinary (n:=11) [4,4,1,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom4421y533 : Both (rowsShape [4,4,2,1]) (columnShape [5,3,3]) :=
  dual (n:=11) [4,4,2,1] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1197504000) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem atom4421y65 : Both (rowsShape [4,4,2,1]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part4421y65

theorem atom4421ya1 : SomeSign (rowsShape [4,4,2,1]) (columnShape [10,1]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part4421ya1

theorem atom443y65 : SomeSign (rowsShape [4,4,3]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part443y65


theorem atom443y74 : SomeSign (rowsShape [4,4,3]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part443y74

theorem atom443y83 : SomeSign (rowsShape [4,4,3]) (columnShape [8,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo.part443y83

theorem atom52211y533 : Both (rowsShape [5,2,2,1,1]) (columnShape [5,3,3]) :=
  dual (n:=11) [5,2,2,1,1] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1836172800) (b:=1516838400) (by decide +kernel) (by decide) (by decide))

theorem atom52211y83 : Both (rowsShape [5,2,2,1,1]) (columnShape [8,3]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,3,1,1,1] [5,2,2,1,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part53111y83 q).source_transpose

theorem atom5222y551 : Both (rowsShape [5,2,2,2]) (columnShape [5,5,1]) :=
  dual (n:=11) [5,2,2,2] [5,5,1] [3,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=399168000) (b:=79833600) (by decide +kernel) (by decide) (by decide))

theorem atom53111y92 : Both (rowsShape [5,3,1,1,1]) (columnShape [9,2]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive.part53111y92

theorem atom53111ya1 : SomeSign (rowsShape [5,3,1,1,1]) (columnShape [10,1]) :=
  ordinary (n:=11) [5,3,1,1,1] [10,1] [2,1,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom5321y65 : Both (rowsShape [5,3,2,1]) (columnShape [6,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part5321y65

theorem atom5321y74 : Both (rowsShape [5,3,2,1]) (columnShape [7,4]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part5321y74

theorem atom5321y83 : Both (rowsShape [5,3,2,1]) (columnShape [8,3]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part5321y83

#print axioms atom5321y83
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
