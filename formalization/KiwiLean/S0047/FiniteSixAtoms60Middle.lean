import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom5_4_2x3_3_2_1_1_1 : Both (rowsShape [5,4,2]) (six 3 3 2 1 1 1) :=
  six_short_double (n:=11) [5,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5_1x3_3_2_2_1 : SomeSign (rowsShape [5,5,1]) (six 3 3 2 2 1 0) :=
  six_short_single (n:=11) [5,5,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5_1x3_3_3_1_1 : SomeSign (rowsShape [5,5,1]) (six 3 3 3 1 1 0) :=
  six_short_single (n:=11) [5,5,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5_1x3_3_3_2 : SomeSign (rowsShape [5,5,1]) (six 3 3 3 2 0 0) :=
  six_short_single (n:=11) [5,5,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5_1x4_4_1_1_1 : SomeSign (rowsShape [5,5,1]) (six 4 4 1 1 1 0) :=
  six_short_single (n:=11) [5,5,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1x3_3_3_1_1 : SomeSign (rowsShape [6,4,1]) (six 3 3 3 1 1 0) :=
  six_short_single (n:=11) [6,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5x4_3_2_2 : SomeSign (rowsShape [6,5]) (six 4 3 2 2 0 0) :=
  six_short_single (n:=11) [6,5] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5x4_4_2_1 : SomeSign (rowsShape [6,5]) (six 4 4 2 1 0 0) :=
  six_short_single (n:=11) [6,5] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5x4_4_3 : SomeSign (rowsShape [6,5]) (six 4 4 3 0 0 0) :=
  six_short_single (n:=11) [6,5] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_3x3_3_3_3 : SomeSign (rowsShape [3,3,3,3]) (six 3 3 3 3 0 0) :=
  six_short_single (n:=12) [3,3,3,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1_1_1x2_2_2_2_2_2 : Both (rowsShape [4,3,2,1,1,1]) (six 2 2 2 2 2 2) :=
  six_short_double (n:=12) [4,3,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_3_1x4_2_2_2_1_1 : Both (rowsShape [4,4,3,1]) (six 4 2 2 2 1 1) :=
  six_short_double (n:=12) [4,4,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_3_1x5_2_2_1_1_1 : Both (rowsShape [4,4,3,1]) (six 5 2 2 1 1 1) :=
  six_short_double (n:=12) [4,4,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5_1_1x3_2_2_2_2_1 : Both (rowsShape [5,5,1,1]) (six 3 2 2 2 2 1) :=
  six_short_double (n:=12) [5,5,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1_1x4_2_2_2_1_1 : Both (rowsShape [6,4,1,1]) (six 4 2 2 2 1 1) :=
  six_short_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1_1x4_3_2_1_1_1 : Both (rowsShape [6,4,1,1]) (six 4 3 2 1 1 1) :=
  six_short_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5_1x3_3_3_3 : SomeSign (rowsShape [6,5,1]) (six 3 3 3 3 0 0) :=
  six_short_single (n:=12) [6,5,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_6x4_4_2_2 : SomeSign (rowsShape [6,6]) (six 4 4 2 2 0 0) :=
  six_short_single (n:=12) [6,6] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_6x4_4_4 : SomeSign (rowsShape [6,6]) (six 4 4 4 0 0 0) :=
  six_short_single (n:=12) [6,6] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_2_1_1_1x2_2_2_2_2_2 : SomeSign (rowsShape [7,2,1,1,1]) (six 2 2 2 2 2 2) :=
  six_short_single (n:=12) [7,2,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_4_1x3_3_3_3 : SomeSign (rowsShape [7,4,1]) (six 3 3 3 3 0 0) :=
  six_short_single (n:=12) [7,4,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom7_4_1x3_3_3_3
end
end KiwiLean.S0047.FiniteCore
