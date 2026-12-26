import KiwiLean.S0047.FiniteSixShort

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom5_3_3x3_2_2_2_1_1 : Both (rowsShape [5,3,3]) (six 3 2 2 2 1 1) :=
  six_short_double (n:=11) [5,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom5_3_3x3_2_2_2_1_1
end
end KiwiLean.S0047.FiniteCore
