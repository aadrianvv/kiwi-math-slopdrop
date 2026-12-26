import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom4_2x3_2_1 : SomeSign (rowsShape [4,2]) (six 3 2 1 0 0 0) :=
  six_short_single (n:=6) [4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_1x4_1_1 : SomeSign (rowsShape [5,1]) (six 4 1 1 0 0 0) :=
  six_short_single (n:=6) [5,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_1x4_2 : SomeSign (rowsShape [5,1]) (six 4 2 0 0 0 0) :=
  six_short_single (n:=6) [5,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_1x5_1 : SomeSign (rowsShape [5,1]) (six 5 1 0 0 0 0) :=
  six_short_single (n:=6) [5,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6x6 : SomeSign (rowsShape [6]) (six 6 0 0 0 0 0) :=
  six_short_single (n:=6) [6] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3x4_3 : SomeSign (rowsShape [4,3]) (six 4 3 0 0 0 0) :=
  six_short_single (n:=7) [4,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_1_1x3_1_1_1_1 : SomeSign (rowsShape [5,1,1]) (six 3 1 1 1 1 0) :=
  six_short_single (n:=7) [5,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom5_1_1x3_1_1_1_1
end
end KiwiLean.S0047.FiniteCore
