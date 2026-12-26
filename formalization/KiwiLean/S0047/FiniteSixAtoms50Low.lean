import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom4_1x4_1 : SomeSign (rowsShape [4,1]) (six 4 1 0 0 0 0) :=
  six_short_single (n:=5) [4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1_1x2_2_2_2_2 : SomeSign (rowsShape [3,3,2,1,1]) (six 2 2 2 2 2 0) :=
  six_short_single (n:=10) [3,3,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom3_3_2_1_1x2_2_2_2_2
end
end KiwiLean.S0047.FiniteCore
