import KiwiLean.S0047.FinitePiece32Upper
import KiwiLean.S0047.FinitePiece33Upper
import KiwiLean.S0047.FinitePiece34x13
import KiwiLean.S0047.FinitePiece37Thirteen
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom43321ya3 : Both (rowsShape [4,3,3,2,1]) (columnShape [10,3]) :=
  dual (n:=13) [4,3,3,2,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=37362124800) (b:=62270208000) (by decide +kernel) (by decide) (by decide))

theorem atom4333y733 : Both (rowsShape [4,3,3,3]) (columnShape [7,3,3]) :=
  dual (n:=13) [4,3,3,3] [7,3,3] [3,3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=49816166400) (b:=49816166400) (by decide +kernel) (by decide) (by decide))

theorem atom44311y733 : Both (rowsShape [4,4,3,1,1]) (columnShape [7,3,3]) :=
  dual (n:=13) [4,4,3,1,1] [7,3,3] [3,3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=485707622400) (b:=485707622400) (by decide +kernel) (by decide) (by decide))

theorem atom44311ya3 : Both (rowsShape [4,4,3,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [4,4,3,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=24908083200) (b:=49816166400) (by decide +kernel) (by decide) (by decide))

theorem atom4432y76 : Both (rowsShape [4,4,3,2]) (columnShape [7,6]) := KiwiLean.S0047.FiniteCore.Pieces.part4432y76

theorem atom4432y85 : Both (rowsShape [4,4,3,2]) (columnShape [8,5]) :=
  dual (n:=13) [4,4,3,2] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=37362124800) (b:=74724249600) (by decide +kernel) (by decide) (by decide))

theorem atom4432ya3 : Both (rowsShape [4,4,3,2]) (columnShape [10,3]) :=
  dual (n:=13) [4,4,3,2] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=37362124800) (b:=62270208000) (by decide +kernel) (by decide) (by decide))

theorem atom4432yd : SomeSign (rowsShape [4,4,3,2]) (columnShape [13]) :=
  single_column (by decide) (by decide) (by decide +kernel)

theorem atom4441y733 : SomeSign (rowsShape [4,4,4,1]) (columnShape [7,3,3]) :=
  ordinary (n:=13) [4,4,4,1] [7,3,3] [3,3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom53311yd : SomeSign (rowsShape [5,3,3,1,1]) (columnShape [13]) :=
  single_column (by decide) (by decide) (by decide +kernel)


theorem atom5332ya3 : Both (rowsShape [5,3,3,2]) (columnShape [10,3]) :=
  dual (n:=13) [5,3,3,2] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=24908083200) (b:=49816166400) (by decide +kernel) (by decide) (by decide))

theorem atom54211y85 : Both (rowsShape [5,4,2,1,1]) (columnShape [8,5]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo.part54211y85

theorem atom5431y652 : Both (rowsShape [5,4,3,1]) (columnShape [6,5,2]) :=
  dual (n:=13) [5,4,3,1] [6,5,2] [3,3,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=1058593536000) (b:=1095955660800) (by decide +kernel) (by decide) (by decide))

theorem atom5431y76 : Both (rowsShape [5,4,3,1]) (columnShape [7,6]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,3,2,1] [5,4,3,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43321y76 q).source_transpose

theorem atom5431y85 : Both (rowsShape [5,4,3,1]) (columnShape [8,5]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,3,2,1] [5,4,3,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43321y85 q).source_transpose

theorem atom5431ya3 : Both (rowsShape [5,4,3,1]) (columnShape [10,3]) :=
  dual (n:=13) [5,4,3,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=37362124800) (b:=62270208000) (by decide +kernel) (by decide) (by decide))

theorem atom553y733 : Both (rowsShape [5,5,3]) (columnShape [7,3,3]) :=
  dual (n:=13) [5,5,3] [7,3,3] [3,3,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=24908083200) (b:=12454041600) (by decide +kernel) (by decide) (by decide))

theorem atom553y76 : Both (rowsShape [5,5,3]) (columnShape [7,6]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part553y76

theorem atom643y85 : SomeSign (rowsShape [6,4,3]) (columnShape [8,5]) :=
  ordinary (n:=13) [6,4,3] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom7111111y76 : SomeSign (rowsShape [7,1,1,1,1,1,1]) (columnShape [7,6]) :=
  ordinary (n:=13) [7,1,1,1,1,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)


theorem atom7111111y85 : SomeSign (rowsShape [7,1,1,1,1,1,1]) (columnShape [8,5]) :=
  ordinary (n:=13) [7,1,1,1,1,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom7111111y94 : SomeSign (rowsShape [7,1,1,1,1,1,1]) (columnShape [9,4]) :=
  ordinary (n:=13) [7,1,1,1,1,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom7111111ya3 : SomeSign (rowsShape [7,1,1,1,1,1,1]) (columnShape [10,3]) :=
  ordinary (n:=13) [7,1,1,1,1,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

#print axioms atom7111111ya3
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
