import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom4_3_1x4_1_1_1_1 : SomeSign (rowsShape [4,3,1]) (six 4 1 1 1 1 0) :=
  six_short_single (n:=8) [4,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom4_3_1x4_1_1_1_1
end
end KiwiLean.S0047.FiniteCore
