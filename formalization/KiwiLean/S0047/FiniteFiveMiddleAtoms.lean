import KiwiLean.S0047.FiniteFiveAtoms
import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom4_3_3_1x3_2_2_2_2 : Both (rowsShape [4,3,3,1]) (five 3 2 2 2 2) :=
  five_double (n:=11) [4,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_2_1x3_2_2_2_2 : Both (rowsShape [4,4,2,1]) (five 3 2 2 2 2) :=
  five_double (n:=11) [4,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_2_1x3_3_3_1_1 : Both (rowsShape [4,4,2,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [4,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_3x3_2_2_2_2 : Both (rowsShape [5,3,3]) (five 3 2 2 2 2) :=
  five_double (n:=11) [5,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5_1x3_3_2_2_1 : Both (rowsShape [5,5,1]) (five 3 3 2 2 1) :=
  five_double (n:=11) [5,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5_1x3_3_3_1_1 : Both (rowsShape [5,5,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [5,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_1x3_3_2_2_1 : Both (rowsShape [6,4,1]) (five 3 3 2 2 1) :=
  five_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_1x3_3_3_1_1 : Both (rowsShape [6,4,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_2_1_1x3_3_2_2_1 : Both (rowsShape [7,2,1,1]) (five 3 3 2 2 1) :=
  five_double (n:=11) [7,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5_2x3_3_2_2_2 : Both (rowsShape [5,5,2]) (five 3 3 2 2 2) :=
  five_double (n:=12) [5,5,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5_2x3_3_3_2_1 : Both (rowsShape [5,5,2]) (five 3 3 3 2 1) :=
  five_double (n:=12) [5,5,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_1_1x3_3_2_2_2 : Both (rowsShape [6,4,1,1]) (five 3 3 2 2 2) :=
  five_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_1_1x3_3_3_2_1 : Both (rowsShape [6,4,1,1]) (five 3 3 3 2 1) :=
  five_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_2x3_3_3_2_1 : Both (rowsShape [6,4,2]) (five 3 3 3 2 1) :=
  five_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_4_1x3_3_3_2_1 : Both (rowsShape [7,4,1]) (five 3 3 3 2 1) :=
  five_double (n:=12) [7,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom7_4_1x3_3_3_2_1
end
end KiwiLean.S0047.FiniteCore
