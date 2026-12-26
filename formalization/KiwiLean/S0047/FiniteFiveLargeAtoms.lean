import KiwiLean.S0047.FiniteFiveAtoms
import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom4_4_3_2x3_3_3_3_1 : SomeSign (rowsShape [4,4,3,2]) (five 3 3 3 3 1) :=
  five_single (n:=13) [4,4,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_4_1x3_3_3_3_1 : Both (rowsShape [4,4,4,1]) (five 3 3 3 3 1) :=
  five_double (n:=13) [4,4,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_4x3_3_3_3_1 : Both (rowsShape [5,4,4]) (five 3 3 3 3 1) :=
  five_double (n:=13) [5,4,4] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5_3x3_3_3_3_1 : Both (rowsShape [5,5,3]) (five 3 3 3 3 1) :=
  five_double (n:=13) [5,5,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_2_1x3_3_3_3_1 : SomeSign (rowsShape [6,4,2,1]) (five 3 3 3 3 1) :=
  five_single (n:=13) [6,4,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_3x3_3_3_3_1 : Both (rowsShape [6,4,3]) (five 3 3 3 3 1) :=
  five_double (n:=13) [6,4,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_5_2x3_3_3_3_1 : Both (rowsShape [6,5,2]) (five 3 3 3 3 1) :=
  five_double (n:=13) [6,5,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_6_1x3_3_3_3_1 : SomeSign (rowsShape [6,6,1]) (five 3 3 3 3 1) :=
  five_single (n:=13) [6,6,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom6_6_1x3_3_3_3_1
end
end KiwiLean.S0047.FiniteCore
