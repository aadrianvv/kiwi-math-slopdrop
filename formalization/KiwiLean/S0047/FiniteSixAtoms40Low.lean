import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom5_2x3_3_1 : SomeSign (rowsShape [5,2]) (six 3 3 1 0 0 0) :=
  six_short_single (n:=7) [5,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2x4_3 : SomeSign (rowsShape [5,2]) (six 4 3 0 0 0 0) :=
  six_short_single (n:=7) [5,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2x3_2_2_1 : SomeSign (rowsShape [4,2,2]) (six 3 2 2 1 0 0) :=
  six_short_single (n:=8) [4,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_1_1_1x2_2_1_1_1_1 : SomeSign (rowsShape [5,1,1,1]) (six 2 2 1 1 1 1) :=
  six_short_single (n:=8) [5,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_1_1_1x2_2_2_1_1 : SomeSign (rowsShape [5,1,1,1]) (six 2 2 2 1 1 0) :=
  six_short_single (n:=8) [5,1,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2x4_4 : SomeSign (rowsShape [6,2]) (six 4 4 0 0 0 0) :=
  six_short_single (n:=8) [6,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_1x2_2_2_2_1 : SomeSign (rowsShape [4,2,2,1]) (six 2 2 2 2 1 0) :=
  six_short_single (n:=9) [4,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_2x2_2_2_2_1_1 : SomeSign (rowsShape [4,2,2,2]) (six 2 2 2 2 1 1) :=
  six_short_single (n:=10) [4,2,2,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_2x2_2_2_2_2 : SomeSign (rowsShape [4,2,2,2]) (six 2 2 2 2 2 0) :=
  six_short_single (n:=10) [4,2,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x3_2_2_2_1 : SomeSign (rowsShape [4,4,2]) (six 3 2 2 2 1 0) :=
  six_short_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_1_1_1x2_2_2_2_2 : SomeSign (rowsShape [5,2,1,1,1]) (six 2 2 2 2 2 0) :=
  six_short_single (n:=10) [5,2,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_1x3_3_2_1_1 : SomeSign (rowsShape [5,4,1]) (six 3 3 2 1 1 0) :=
  six_short_single (n:=10) [5,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom5_4_1x3_3_2_1_1
end
end KiwiLean.S0047.FiniteCore
