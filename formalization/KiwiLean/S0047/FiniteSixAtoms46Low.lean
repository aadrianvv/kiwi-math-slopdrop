import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom3_2_2x2_1_1_1_1_1 : SomeSign (rowsShape [3,2,2]) (six 2 1 1 1 1 1) :=
  six_short_single (n:=7) [3,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1_1_1x2_2_2_1_1_1 : SomeSign (rowsShape [3,3,1,1,1]) (six 2 2 2 1 1 1) :=
  six_short_single (n:=9) [3,3,1,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1x5_1_1_1_1 : SomeSign (rowsShape [4,4,1]) (six 5 1 1 1 1 0) :=
  six_short_single (n:=9) [4,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1_1x3_3_2_2 : SomeSign (rowsShape [4,4,1,1]) (six 3 3 2 2 0 0) :=
  six_short_single (n:=10) [4,4,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1_1x5_1_1_1_1_1 : Both (rowsShape [5,3,1,1]) (six 5 1 1 1 1 1) :=
  six_short_double (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_1x5_1_1_1_1_1 : SomeSign (rowsShape [6,3,1]) (six 5 1 1 1 1 1) :=
  six_short_single (n:=10) [6,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom6_3_1x5_1_1_1_1_1
end
end KiwiLean.S0047.FiniteCore
