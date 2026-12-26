import KiwiLean.S0047.FiniteFivePadded

/-! Small signed packets for the lower five-row boundary. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom3_2_2_2_1_1x3_3_3_1_1 : SomeSign (rowsShape [3,2,2,2,1,1]) (five 3 3 3 1 1) :=
  five_single (n:=11) [3,2,2,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_2_1x3_3_3_1_1 : SomeSign (rowsShape [3,3,2,2,1]) (five 3 3 3 1 1) :=
  five_single (n:=11) [3,3,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3_1_1x3_3_3_1_1 : Both (rowsShape [3,3,3,1,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [3,3,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_2_1x3_3_3_1_1 : Both (rowsShape [4,2,2,2,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [4,2,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_2x3_3_3_1_1 : Both (rowsShape [4,3,2,2]) (five 3 3 3 1 1) :=
  five_double (n:=11) [4,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1_1x3_3_3_1_1 : Both (rowsShape [4,4,1,1,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [4,4,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_3x3_3_3_1_1 : SomeSign (rowsShape [4,4,3]) (five 3 3 3 1 1) :=
  five_single (n:=11) [4,4,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_2_1_1x3_3_3_1_1 : Both (rowsShape [5,2,2,1,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [5,2,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_1_1_1x3_3_3_1_1 : Both (rowsShape [5,3,1,1,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [5,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_2_1x3_2_2_2_2 : Both (rowsShape [5,3,2,1]) (five 3 2 2 2 2) :=
  five_double (n:=11) [5,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_2_1x3_3_3_1_1 : Both (rowsShape [5,3,2,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [5,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_3x3_3_3_1_1 : SomeSign (rowsShape [5,3,3]) (five 3 3 3 1 1) :=
  five_single (n:=11) [5,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_2x3_2_2_2_2 : Both (rowsShape [5,4,2]) (five 3 2 2 2 2) :=
  five_double (n:=11) [5,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_2x3_3_3_1_1 : Both (rowsShape [5,4,2]) (five 3 3 3 1 1) :=
  five_double (n:=11) [5,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_2_2_1x3_3_3_1_1 : SomeSign (rowsShape [6,2,2,1]) (five 3 3 3 1 1) :=
  five_single (n:=11) [6,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1_1x3_3_2_2_1 : Both (rowsShape [6,3,1,1]) (five 3 3 2 2 1) :=
  five_double (n:=11) [6,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1_1x3_3_3_1_1 : Both (rowsShape [6,3,1,1]) (five 3 3 3 1 1) :=
  five_double (n:=11) [6,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_1x4_2_2_2_1 : Both (rowsShape [6,4,1]) (five 4 2 2 2 1) :=
  five_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_3_1x4_4_1_1_1 : Both (rowsShape [7,3,1]) (five 4 4 1 1 1) :=
  five_double (n:=11) [7,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_2_1x3_3_2_2_2 : Both (rowsShape [5,4,2,1]) (five 3 3 2 2 2) :=
  five_double (n:=12) [5,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_2_1x4_3_3_1_1 : Both (rowsShape [5,4,2,1]) (five 4 3 3 1 1) :=
  five_double (n:=12) [5,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_2_1x4_4_2_1_1 : Both (rowsShape [5,4,2,1]) (five 4 4 2 1 1) :=
  five_double (n:=12) [5,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_2_1x3_3_2_2_2 : Both (rowsShape [6,3,2,1]) (five 3 3 2 2 2) :=
  five_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_2_1x3_3_3_2_1 : Both (rowsShape [6,3,2,1]) (five 3 3 3 2 1) :=
  five_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_2x3_3_2_2_2 : Both (rowsShape [6,4,2]) (five 3 3 2 2 2) :=
  five_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_2x4_2_2_2_2 : Both (rowsShape [6,4,2]) (five 4 2 2 2 2) :=
  five_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4_2x4_3_2_2_1 : Both (rowsShape [6,4,2]) (five 4 3 2 2 1) :=
  five_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_5_1x3_3_2_2_2 : Both (rowsShape [6,5,1]) (five 3 3 2 2 2) :=
  five_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_5_1x3_3_3_2_1 : Both (rowsShape [6,5,1]) (five 3 3 3 2 1) :=
  five_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_5_1x4_3_3_1_1 : Both (rowsShape [6,5,1]) (five 4 3 3 1 1) :=
  five_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_5_1x5_2_2_2_1 : Both (rowsShape [6,5,1]) (five 5 2 2 2 1) :=
  five_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_5_1x6_2_2_1_1 : Both (rowsShape [6,5,1]) (five 6 2 2 1 1) :=
  five_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_3_1_1x3_3_2_2_2 : Both (rowsShape [7,3,1,1]) (five 3 3 2 2 2) :=
  five_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_3_1_1x3_3_3_2_1 : Both (rowsShape [7,3,1,1]) (five 3 3 3 2 1) :=
  five_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_3_1_1x4_2_2_2_2 : Both (rowsShape [7,3,1,1]) (five 4 2 2 2 2) :=
  five_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_3_2x3_3_2_2_2 : Both (rowsShape [7,3,2]) (five 3 3 2 2 2) :=
  five_double (n:=12) [7,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_3_2x3_3_3_2_1 : Both (rowsShape [7,3,2]) (five 3 3 3 2 1) :=
  five_double (n:=12) [7,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_4_1x4_3_3_1_1 : Both (rowsShape [7,4,1]) (five 4 3 3 1 1) :=
  five_double (n:=12) [7,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom7_4_1x4_4_2_1_1 : SomeSign (rowsShape [7,4,1]) (five 4 4 2 1 1) :=
  five_single (n:=12) [7,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom7_4_1x4_4_2_1_1
end
end KiwiLean.S0047.FiniteCore
