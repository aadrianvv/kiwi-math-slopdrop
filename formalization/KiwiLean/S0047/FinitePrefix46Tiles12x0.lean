import KiwiLean.S0047.FinitePiece29Mid
import KiwiLean.S0047.FinitePiece31Mid
import KiwiLean.S0047.FinitePiece33Mid
import KiwiLean.S0047.FinitePiece37Mid
import KiwiLean.S0047.FinitePiece44x12x1
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom33321y75 : Both (rowsShape [3,3,3,2,1]) (columnShape [7,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part33321y75

theorem atom33321y93 : SomeSign (rowsShape [3,3,3,2,1]) (columnShape [9,3]) :=
  ordinary (n:=12) [3,3,3,2,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom432111y75 : Both (rowsShape [4,3,2,1,1,1]) (columnShape [7,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part432111y75

theorem atom432111y93 : Both (rowsShape [4,3,2,1,1,1]) (columnShape [9,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part432111y93

theorem atom43221y93 : Both (rowsShape [4,3,2,2,1]) (columnShape [9,3]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,4,2,1] [4,3,2,2,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.FortyFour.part5421y93 q).source_transpose

theorem atom43311y3333 : Both (rowsShape [4,3,3,1,1]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [4,3,3,1,1] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=12454041600) (b:=3832012800) (by decide +kernel) (by decide) (by decide))

theorem atom43311y552 : SomeSign (rowsShape [4,3,3,1,1]) (columnShape [5,5,2]) :=
  ordinary (n:=12) [4,3,3,1,1] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom43311y66 : Both (rowsShape [4,3,3,1,1]) (columnShape [6,6]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,3,3,1] [4,3,3,1,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part5331y66 q).source_transpose

theorem atom43311y75 : Both (rowsShape [4,3,3,1,1]) (columnShape [7,5]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part43311y75

theorem atom43311y93 : Both (rowsShape [4,3,3,1,1]) (columnShape [9,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43311y93


theorem atom4332y3333 : Both (rowsShape [4,3,3,2]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [4,3,3,2] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=6706022400) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem atom4332y552 : Both (rowsShape [4,3,3,2]) (columnShape [5,5,2]) :=
  dual (n:=12) [4,3,3,2] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=9580032000) (b:=10538035200) (by decide +kernel) (by decide) (by decide))

theorem atom4332y93 : Both (rowsShape [4,3,3,2]) (columnShape [9,3]) :=
  dual (n:=12) [4,3,3,2] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2874009600) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem atom44211y93 : Both (rowsShape [4,4,2,1,1]) (columnShape [9,3]) :=
  dual (n:=12) [4,4,2,1,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2874009600) (b:=2874009600) (by decide +kernel) (by decide) (by decide))

theorem atom4422y3333 : Both (rowsShape [4,4,2,2]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [4,4,2,2] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7664025600) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem atom4422y66 : Both (rowsShape [4,4,2,2]) (columnShape [6,6]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part4422y66

theorem atom4422y75 : Both (rowsShape [4,4,2,2]) (columnShape [7,5]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part4422y75

theorem atom4422y822 : Both (rowsShape [4,4,2,2]) (columnShape [8,2,2]) :=
  dual (n:=12) [4,4,2,2] [8,2,2] [3,3,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=6706022400) (b:=8622028800) (by decide +kernel) (by decide) (by decide))

theorem atom4422ya2 : Both (rowsShape [4,4,2,2]) (columnShape [10,2]) :=
  dual (n:=12) [4,4,2,2] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1916006400) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem atom4422yc : SomeSign (rowsShape [4,4,2,2]) (columnShape [12]) :=
  single_column (by decide) (by decide) (by decide +kernel)

#print axioms atom4422yc
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
