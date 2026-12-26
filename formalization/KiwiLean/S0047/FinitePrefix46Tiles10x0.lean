import KiwiLean.S0047.FinitePiece27Low
import KiwiLean.S0047.FinitePiece29Low
import KiwiLean.S0047.FinitePiece31Low
import KiwiLean.S0047.FinitePiece33Low
import KiwiLean.S0047.FinitePiece34Low
import KiwiLean.S0047.FinitePiece35Low
import KiwiLean.S0047.FinitePiece37Low
import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37
import KiwiLean.S0047.FiniteSharedLow
import KiwiLean.S0047.FinitePieceOrdinary
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom2y11 : SomeSign (rowsShape [2]) (columnShape [1,1]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part2y11

theorem atom21y21 : SomeSign (rowsShape [2,1]) (columnShape [2,1]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive.part21y21

theorem atom221y32 : SomeSign (rowsShape [2,2,1]) (columnShape [3,2]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part221y32

theorem atom222y33 : SomeSign (rowsShape [2,2,2]) (columnShape [3,3]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part222y33

theorem atom22221y333 : SomeSign (rowsShape [2,2,2,2,1]) (columnShape [3,3,3]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,4] [2,2,2,2,1]))]
  obtain ⟨q,hq⟩ := KiwiLean.S0047.FiniteCore.routeAtom54x333
  exact ⟨q,hq.source_transpose⟩

theorem atom311y32 : Both (rowsShape [3,1,1]) (columnShape [3,2]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part311y32

theorem atom311y41 : SomeSign (rowsShape [3,1,1]) (columnShape [4,1]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part311y41

theorem atom3111y33 : SomeSign (rowsShape [3,1,1,1]) (columnShape [3,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part3111y33

theorem atom32y32 : SomeSign (rowsShape [3,2]) (columnShape [3,2]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part32y32

theorem atom32y41 : SomeSign (rowsShape [3,2]) (columnShape [4,1]) := KiwiLean.S0047.FiniteCore.Pieces.part32y41

theorem atom321y33 : SomeSign (rowsShape [3,2,1]) (columnShape [3,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part321y33

theorem atom321y51 : Both (rowsShape [3,2,1]) (columnShape [5,1]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part321y51

theorem atom321111y333 : SomeSign (rowsShape [3,2,1,1,1,1]) (columnShape [3,3,3]) :=
  ordinary (n:=9) [3,2,1,1,1,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom322y61 : SomeSign (rowsShape [3,2,2]) (columnShape [6,1]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part322y61

theorem atom3221y53 : Both (rowsShape [3,2,2,1]) (columnShape [5,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part3221y53

theorem atom3222y63 : SomeSign (rowsShape [3,2,2,2]) (columnShape [6,3]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,4,1] [3,2,2,2]))]
  obtain ⟨q,hq⟩ := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part441y63
  exact ⟨q,hq.source_transpose⟩

theorem atom32221y64 : SomeSign (rowsShape [3,2,2,2,1]) (columnShape [6,4]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,4,1] [3,2,2,2,1]))]
  obtain ⟨q,hq⟩ := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part541y64
  exact ⟨q,hq.source_transpose⟩

theorem atom33y33 : SomeSign (rowsShape [3,3]) (columnShape [3,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part33y33

theorem atom331y43 : SomeSign (rowsShape [3,3,1]) (columnShape [4,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part331y43

theorem atom3311y53 : SomeSign (rowsShape [3,3,1,1]) (columnShape [5,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part3311y53

theorem atom33111y63 : SomeSign (rowsShape [3,3,1,1,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.routeAtom33111x63

theorem atom332y71 : SomeSign (rowsShape [3,3,2]) (columnShape [7,1]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part332y71

theorem atom3321y63 : Both (rowsShape [3,3,2,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part3321y63

theorem atom3321y711 : Both (rowsShape [3,3,2,1]) (columnShape [7,1,1]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [4,3,2] [3,3,2,1]))]
  exact fun q => (KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part432y711 q).source_transpose

theorem atom33211y73 : Both (rowsShape [3,3,2,1,1]) (columnShape [7,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part33211y73

theorem atom333y333 : SomeSign (rowsShape [3,3,3]) (columnShape [3,3,3]) := KiwiLean.S0047.FiniteCore.routeAtom333x333

theorem atom3331y73 : Both (rowsShape [3,3,3,1]) (columnShape [7,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne.part3331y73

theorem atom411y33 : SomeSign (rowsShape [4,1,1]) (columnShape [3,3]) := KiwiLean.S0047.FiniteCore.Pieces.Shared.part411y33

theorem atom4111y43 : Both (rowsShape [4,1,1,1]) (columnShape [4,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive.part4111y43

theorem atom4111y61 : SomeSign (rowsShape [4,1,1,1]) (columnShape [6,1]) :=
  ordinary (n:=7) [4,1,1,1] [6,1] [2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)


theorem atom41111y62 : SomeSign (rowsShape [4,1,1,1,1]) (columnShape [6,2]) := by
  rw [←source_turn (short_turn (by decide : ShortTurn [5,1,1,1] [4,1,1,1,1]))]
  obtain ⟨q,hq⟩ := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part5111y62
  exact ⟨q,hq.source_transpose⟩

theorem atom42y33 : SomeSign (rowsShape [4,2]) (columnShape [3,3]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part42y33

theorem atom42y411 : SomeSign (rowsShape [4,2]) (columnShape [4,1,1]) := KiwiLean.S0047.FiniteCore.routeAtom42x411

theorem atom421y61 : SomeSign (rowsShape [4,2,1]) (columnShape [6,1]) := KiwiLean.S0047.FiniteCore.Pieces.part421y61

theorem atom4211y611 : Both (rowsShape [4,2,1,1]) (columnShape [6,1,1]) :=
  dual (n:=8) [4,2,1,1] [6,1,1] [3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=241920) (b:=80640) (by decide +kernel) (by decide) (by decide))

theorem atom42111y333 : Both (rowsShape [4,2,1,1,1]) (columnShape [3,3,3]) :=
  dual (n:=9) [4,2,1,1,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=2177280) (by decide +kernel) (by decide) (by decide))

theorem atom42111y63 : Both (rowsShape [4,2,1,1,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part42111y63

theorem atom422y53 : SomeSign (rowsShape [4,2,2]) (columnShape [5,3]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part422y53

theorem atom4221y333 : Both (rowsShape [4,2,2,1]) (columnShape [3,3,3]) :=
  dual (n:=9) [4,2,2,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=2903040) (by decide +kernel) (by decide) (by decide))

theorem atom4221y63 : Both (rowsShape [4,2,2,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part4221y63

theorem atom43y43 : SomeSign (rowsShape [4,3]) (columnShape [4,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43y43

theorem atom431y53 : Both (rowsShape [4,3,1]) (columnShape [5,3]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part431y53

theorem atom4311y333 : Both (rowsShape [4,3,1,1]) (columnShape [3,3,3]) :=
  dual (n:=9) [4,3,1,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=2903040) (by decide +kernel) (by decide) (by decide))

theorem atom4311y63 : Both (rowsShape [4,3,1,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part4311y63

theorem atom43111y73 : Both (rowsShape [4,3,1,1,1]) (columnShape [7,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part43111y73

theorem atom432y333 : SomeSign (rowsShape [4,3,2]) (columnShape [3,3,3]) := KiwiLean.S0047.FiniteCore.routeAtom432x333

theorem atom432y711 : Both (rowsShape [4,3,2]) (columnShape [7,1,1]) := KiwiLean.S0047.FiniteCore.Pieces.TwentySeven.part432y711

theorem atom4321y91 : Both (rowsShape [4,3,2,1]) (columnShape [9,1]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive.part4321y91

theorem atom433y73 : Both (rowsShape [4,3,3]) (columnShape [7,3]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part433y73

theorem atom433y91 : SomeSign (rowsShape [4,3,3]) (columnShape [9,1]) :=
  ordinary (n:=10) [4,3,3] [9,1] [2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem atom441y333 : SomeSign (rowsShape [4,4,1]) (columnShape [3,3,3]) := KiwiLean.S0047.FiniteCore.routeAtom441x333

theorem atom441y522 : SomeSign (rowsShape [4,4,1]) (columnShape [5,2,2]) := ⟨true,KiwiLean.S0047.FiniteCore.Pieces.Shared.part441y522 true⟩

theorem atom441y63 : SomeSign (rowsShape [4,4,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.Pieces.TwentyNine.part441y63

theorem atom4411y73 : Both (rowsShape [4,4,1,1]) (columnShape [7,3]) := KiwiLean.S0047.FiniteCore.Pieces.part4411y73

theorem atom51111y72 : Both (rowsShape [5,1,1,1,1]) (columnShape [7,2]) :=
  dual (n:=9) [5,1,1,1,1] [7,2] [2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem atom521y332 : Both (rowsShape [5,2,1]) (columnShape [3,3,2]) :=
  dual (n:=8) [5,2,1] [3,3,2] [3,3,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=161280) (b:=161280) (by decide +kernel) (by decide) (by decide))

theorem atom5211y333 : Both (rowsShape [5,2,1,1]) (columnShape [3,3,3]) :=
  dual (n:=9) [5,2,1,1] [3,3,3] [3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=2177280) (by decide +kernel) (by decide) (by decide))

theorem atom5221y73 : Both (rowsShape [5,2,2,1]) (columnShape [7,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree.part5221y73

theorem atom531y63 : SomeSign (rowsShape [5,3,1]) (columnShape [6,3]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part531y63

theorem atom54y333 : SomeSign (rowsShape [5,4]) (columnShape [3,3,3]) := KiwiLean.S0047.FiniteCore.routeAtom54x333


theorem atom63y333 : SomeSign (rowsShape [6,3]) (columnShape [3,3,3]) := KiwiLean.S0047.FiniteCore.routeAtom63x333

theorem atom631y532 : Both (rowsShape [6,3,1]) (columnShape [5,3,2]) := KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven.part631y532

#print axioms atom631y532
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
