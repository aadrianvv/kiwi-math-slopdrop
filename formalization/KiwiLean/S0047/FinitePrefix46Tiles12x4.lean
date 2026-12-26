import KiwiLean.S0047.FinitePiece31Mid
import KiwiLean.S0047.FinitePiece37Mid
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom6321y66 : Both (rowsShape [6,3,2,1]) (columnShape [6,6]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,2,1,1,1] [6,3,2,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part432111y66 q).source_transpose

theorem atom633y552 : Both (rowsShape [6,3,3]) (columnShape [5,5,2]) :=
  dual (n:=12) [6,3,3] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1916006400) (b:=2874009600) (by decide +kernel) (by decide) (by decide))

theorem atom633y66 : SomeSign (rowsShape [6,3,3]) (columnShape [6,6]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [3,3,3,1,1,1] [6,3,3]))]
  obtain ⟨q,hq⟩ := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part333111y66
  exact ⟨q,hq.source_transpose⟩

theorem atom6411y66 : SomeSign (rowsShape [6,4,1,1]) (columnShape [6,6]) :=
  ordinary (n:=12) [6,4,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom651y552 : Both (rowsShape [6,5,1]) (columnShape [5,5,2]) :=
  dual (n:=12) [6,5,1] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem atom7311y3333 : Both (rowsShape [7,3,1,1]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [7,3,1,1] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=4790016000) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem atom7311y822 : SomeSign (rowsShape [7,3,1,1]) (columnShape [8,2,2]) :=
  ordinary (n:=12) [7,3,1,1] [8,2,2] [3,3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom732y552 : Both (rowsShape [7,3,2]) (columnShape [5,5,2]) :=
  dual (n:=12) [7,3,2] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem atom741y444 : SomeSign (rowsShape [7,4,1]) (columnShape [4,4,4]) :=
  ordinary (n:=12) [7,4,1] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom75y3333 : SomeSign (rowsShape [7,5]) (columnShape [3,3,3,3]) :=
  ordinary (n:=12) [7,5] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)


theorem atom84y3333 : SomeSign (rowsShape [8,4]) (columnShape [3,3,3,3]) :=
  ordinary (n:=12) [8,4] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

#print axioms atom84y3333
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
