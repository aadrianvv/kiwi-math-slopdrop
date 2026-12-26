import KiwiLean.S0047.FiniteFiveAtoms
import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom6_5_4x3_3_3_3_3 : Both (rowsShape [6,5,4]) (five 3 3 3 3 3) :=
  five_double (n:=15) [6,5,4] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_6_2x3_3_3_3_3 : SomeSign (rowsShape [7,6,2]) (five 3 3 3 3 3) :=
  five_single (n:=15) [7,6,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom7_6_2x3_3_3_3_3
end
end KiwiLean.S0047.FiniteCore
