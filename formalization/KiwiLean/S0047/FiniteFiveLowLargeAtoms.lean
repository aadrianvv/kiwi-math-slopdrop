import KiwiLean.S0047.FiniteFivePadded

/-! Small signed packets for the lower five-row boundary. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom7_4_1_1x4_4_3_1_1 : Both (rowsShape [7,4,1,1]) (five 4 4 3 1 1) :=
  five_double (n:=13) [7,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_2_2x4_4_4_1_1 : SomeSign (rowsShape [6,4,2,2]) (five 4 4 4 1 1) :=
  five_single (n:=14) [6,4,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_3_1x4_4_4_1_1 : SomeSign (rowsShape [6,4,3,1]) (five 4 4 4 1 1) :=
  five_single (n:=14) [6,4,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_5_2x4_4_4_1_1 : Both (rowsShape [7,5,2]) (five 4 4 4 1 1) :=
  five_double (n:=14) [7,5,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom7_5_2x4_4_4_1_1
end
end KiwiLean.S0047.FiniteCore
