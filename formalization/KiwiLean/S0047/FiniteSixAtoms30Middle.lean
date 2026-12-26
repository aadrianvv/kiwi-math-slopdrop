import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom3_3_3_1_1x2_2_2_2_2_1 : SomeSign (rowsShape [3,3,3,1,1]) (six 2 2 2 2 2 1) :=
  six_short_single (n:=11) [3,3,3,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_2x2_2_2_2_2_1 : SomeSign (rowsShape [3,3,3,2]) (six 2 2 2 2 2 1) :=
  six_short_single (n:=11) [3,3,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1_1_1x2_2_2_2_2_1 : SomeSign (rowsShape [4,4,1,1,1]) (six 2 2 2 2 2 1) :=
  six_short_single (n:=11) [4,4,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_2x3_2_2_2_2 : SomeSign (rowsShape [6,3,2]) (six 3 2 2 2 2 0) :=
  six_short_single (n:=11) [6,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_2_1x2_2_2_2_2_2 : SomeSign (rowsShape [3,3,3,2,1]) (six 2 2 2 2 2 2) :=
  six_short_single (n:=12) [3,3,3,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2_1_1x2_2_2_2_2_2 : Both (rowsShape [4,4,2,1,1]) (six 2 2 2 2 2 2) :=
  six_short_double (n:=12) [4,4,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_3_1x2_2_2_2_2_2 : SomeSign (rowsShape [4,4,3,1]) (six 2 2 2 2 2 2) :=
  six_short_single (n:=12) [4,4,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_3x2_2_2_2_2_2 : SomeSign (rowsShape [5,4,3]) (six 2 2 2 2 2 2) :=
  six_short_single (n:=12) [5,4,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_3x3_2_2_2_2_1 : Both (rowsShape [5,4,3]) (six 3 2 2 2 2 1) :=
  six_short_double (n:=12) [5,4,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_3x3_3_2_2_1_1 : Both (rowsShape [5,4,3]) (six 3 3 2 2 1 1) :=
  six_short_double (n:=12) [5,4,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_3x3_3_3_1_1_1 : Both (rowsShape [5,4,3]) (six 3 3 3 1 1 1) :=
  six_short_double (n:=12) [5,4,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_3x4_3_2_1_1_1 : Both (rowsShape [5,4,3]) (six 4 3 2 1 1 1) :=
  six_short_double (n:=12) [5,4,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_3x4_4_1_1_1_1 : Both (rowsShape [5,4,3]) (six 4 4 1 1 1 1) :=
  six_short_double (n:=12) [5,4,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom5_4_3x4_4_1_1_1_1
end
end KiwiLean.S0047.FiniteCore
