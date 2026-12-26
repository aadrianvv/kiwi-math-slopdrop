import KiwiLean.S0047.FinitePiece29Mid
import KiwiLean.S0047.FinitePiece31Mid
import KiwiLean.S0047.FinitePiece32Low
import KiwiLean.S0047.FinitePiece33Mid
import KiwiLean.S0047.FinitePiece34Mid
import KiwiLean.S0047.FinitePiece37Mid
import KiwiLean.S0047.FinitePiece44x12x0
import KiwiLean.S0047.FinitePiece44x12x1
import KiwiLean.S0047.FinitePiece44x12x3
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom4431y3333 : Both (rowsShape [4,4,3,1]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [4,4,3,1] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=6706022400) (b:=958003200) (by decide +kernel) (by decide) (by decide))

theorem atom4431y66 : SomeSign (rowsShape [4,4,3,1]) (columnShape [6,6]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part4431y66

theorem atom4431y75 : Both (rowsShape [4,4,3,1]) (columnShape [7,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,3,2] [4,4,3,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.part4332y75 q).source_transpose

theorem atom4431y84 : Both (rowsShape [4,4,3,1]) (columnShape [8,4]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,3,2] [4,4,3,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.part4332y84 q).source_transpose

theorem atom4431y93 : Both (rowsShape [4,4,3,1]) (columnShape [9,3]) :=
  dual (n:=12) [4,4,3,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=2874009600) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem atom4431ya2 : Both (rowsShape [4,4,3,1]) (columnShape [10,2]) :=
  dual (n:=12) [4,4,3,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=958003200) (b:=1916006400) (by decide +kernel) (by decide) (by decide))

theorem atom53211y3333 : Both (rowsShape [5,3,2,1,1]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [5,3,2,1,1] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=34488115200) (b:=21076070400) (by decide +kernel) (by decide) (by decide))

theorem atom53211yc : SomeSign (rowsShape [5,3,2,1,1]) (columnShape [12]) :=
  single_column (by decide) (by decide) (by decide +kernel)

theorem atom5322y75 : Both (rowsShape [5,3,2,2]) (columnShape [7,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,4,2,1,1] [5,3,2,2]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part44211y75 q).source_transpose

theorem atom5331y3333 : Both (rowsShape [5,3,3,1]) (columnShape [3,3,3,3]) :=
  dual (n:=12) [5,3,3,1] [3,3,3,3] [4,4,4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=12454041600) (b:=3832012800) (by decide +kernel) (by decide) (by decide))


theorem atom5331y66 : Both (rowsShape [5,3,3,1]) (columnShape [6,6]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part5331y66

theorem atom5331y93 : Both (rowsShape [5,3,3,1]) (columnShape [9,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part5331y93

theorem atom5331ya2 : Both (rowsShape [5,3,3,1]) (columnShape [10,2]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,3,1,1] [5,3,3,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.FortyFour.part43311ya2 q).source_transpose

theorem atom543y552 : Both (rowsShape [5,4,3]) (columnShape [5,5,2]) :=
  dual (n:=12) [5,4,3] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=4790016000) (b:=5748019200) (by decide +kernel) (by decide) (by decide))

theorem atom543y66 : SomeSign (rowsShape [5,4,3]) (columnShape [6,6]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo.part543y66

theorem atom543y75 : Both (rowsShape [5,4,3]) (columnShape [7,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part543y75

theorem atom6111111y75 : SomeSign (rowsShape [6,1,1,1,1,1,1]) (columnShape [7,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [7,1,1,1,1,1] [6,1,1,1,1,1,1]))]
  obtain ⟨q,hq⟩ := KiwiLean.S0047.FiniteCore.Pieces.FortyFour.part711111y75
  exact ⟨q,hq.source_transpose⟩

theorem atom63111y66 : Both (rowsShape [6,3,1,1,1]) (columnShape [6,6]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part63111y66

theorem atom63111ya2 : Both (rowsShape [6,3,1,1,1]) (columnShape [10,2]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,2,2,1,1,1] [6,3,1,1,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.FortyFour.part522111ya2 q).source_transpose

theorem atom6321y552 : Both (rowsShape [6,3,2,1]) (columnShape [5,5,2]) :=
  dual (n:=12) [6,3,2,1] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=32572108800) (b:=33530112000) (by decide +kernel) (by decide) (by decide))

#print axioms atom6321y552
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
