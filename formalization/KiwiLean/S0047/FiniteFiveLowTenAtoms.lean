import KiwiLean.S0047.FiniteFivePadded

/-! Small signed packets for the lower five-row boundary. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom3_2_2_2_1x2_2_2_2_2 : SomeSign (rowsShape [3,2,2,2,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [3,2,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_2_1x3_3_2_1_1 : Both (rowsShape [3,2,2,2,1]) (five 3 3 2 1 1) :=
  five_double (n:=10) [3,2,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_2_1x3_3_3_1 : SomeSign (rowsShape [3,2,2,2,1]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [3,2,2,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1_1x3_2_2_2_1 : Both (rowsShape [3,3,2,1,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [3,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1_1x3_3_2_1_1 : Both (rowsShape [3,3,2,1,1]) (five 3 3 2 1 1) :=
  five_double (n:=10) [3,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1_1x4_3_1_1_1 : Both (rowsShape [3,3,2,1,1]) (five 4 3 1 1 1) :=
  five_double (n:=10) [3,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_2x3_2_2_2_1 : Both (rowsShape [3,3,2,2]) (five 3 2 2 2 1) :=
  five_double (n:=10) [3,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_2x3_3_3_1 : SomeSign (rowsShape [3,3,2,2]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [3,3,2,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_2x4_3_1_1_1 : Both (rowsShape [3,3,2,2]) (five 4 3 1 1 1) :=
  five_double (n:=10) [3,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_2x5_2_1_1_1 : Both (rowsShape [3,3,2,2]) (five 5 2 1 1 1) :=
  five_double (n:=10) [3,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3_1x3_3_3_1 : SomeSign (rowsShape [3,3,3,1]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [3,3,3,1] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3_1x4_3_1_1_1 : Both (rowsShape [3,3,3,1]) (five 4 3 1 1 1) :=
  five_double (n:=10) [3,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3_1x5_2_1_1_1 : Both (rowsShape [3,3,3,1]) (five 5 2 1 1 1) :=
  five_double (n:=10) [3,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1_1_1x2_2_2_2_2 : SomeSign (rowsShape [4,3,1,1,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [4,3,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1_1_1x4_3_1_1_1 : Both (rowsShape [4,3,1,1,1]) (five 4 3 1 1 1) :=
  five_double (n:=10) [4,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1_1_1x5_2_1_1_1 : Both (rowsShape [4,3,1,1,1]) (five 5 2 1 1 1) :=
  five_double (n:=10) [4,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x3_2_2_2_1 : Both (rowsShape [4,3,2,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x3_3_2_1_1 : Both (rowsShape [4,3,2,1]) (five 3 3 2 1 1) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x3_3_2_2 : SomeSign (rowsShape [4,3,2,1]) (five 3 3 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [4,3,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x3_3_3_1 : SomeSign (rowsShape [4,3,2,1]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [4,3,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x4_2_2_1_1 : Both (rowsShape [4,3,2,1]) (five 4 2 2 1 1) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x4_3_1_1_1 : Both (rowsShape [4,3,2,1]) (five 4 3 1 1 1) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x5_2_1_1_1 : Both (rowsShape [4,3,2,1]) (five 5 2 1 1 1) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x6_1_1_1_1 : Both (rowsShape [4,3,2,1]) (five 6 1 1 1 1) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x3_3_2_1_1 : Both (rowsShape [4,3,3]) (five 3 3 2 1 1) :=
  five_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x3_3_2_2 : SomeSign (rowsShape [4,3,3]) (five 3 3 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [4,3,3] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x3_3_3_1 : SomeSign (rowsShape [4,3,3]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [4,3,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x4_2_2_1_1 : Both (rowsShape [4,3,3]) (five 4 2 2 1 1) :=
  five_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x4_3_1_1_1 : Both (rowsShape [4,3,3]) (five 4 3 1 1 1) :=
  five_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x5_2_1_1_1 : Both (rowsShape [4,3,3]) (five 5 2 1 1 1) :=
  five_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x6_1_1_1_1 : Both (rowsShape [4,3,3]) (five 6 1 1 1 1) :=
  five_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x3_2_2_2_1 : Both (rowsShape [4,4,1,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [4,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x3_3_2_1_1 : Both (rowsShape [4,4,1,1]) (five 3 3 2 1 1) :=
  five_double (n:=10) [4,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x4_2_2_1_1 : Both (rowsShape [4,4,1,1]) (five 4 2 2 1 1) :=
  five_double (n:=10) [4,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x4_3_1_1_1 : Both (rowsShape [4,4,1,1]) (five 4 3 1 1 1) :=
  five_double (n:=10) [4,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x5_2_1_1_1 : Both (rowsShape [4,4,1,1]) (five 5 2 1 1 1) :=
  five_double (n:=10) [4,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x6_1_1_1_1 : Both (rowsShape [4,4,1,1]) (five 6 1 1 1 1) :=
  five_double (n:=10) [4,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_2x3_3_2_1_1 : Both (rowsShape [4,4,2]) (five 3 3 2 1 1) :=
  five_double (n:=10) [4,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_2x3_3_2_2 : SomeSign (rowsShape [4,4,2]) (five 3 3 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_2x3_3_3_1 : SomeSign (rowsShape [4,4,2]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1_1_1x2_2_2_2_2 : Both (rowsShape [5,2,1,1,1]) (five 2 2 2 2 2) :=
  five_double (n:=10) [5,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1_1_1x3_3_2_1_1 : SomeSign (rowsShape [5,2,1,1,1]) (five 3 3 2 1 1) :=
  five_single (n:=10) [5,2,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_2x3_3_2_1_1 : Both (rowsShape [5,3,2]) (five 3 3 2 1 1) :=
  five_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_2x3_3_3_1 : SomeSign (rowsShape [5,3,2]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [5,3,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5x3_3_3_1 : SomeSign (rowsShape [5,5]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [5,5] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_5x4_2_2_2 : SomeSign (rowsShape [5,5]) (five 4 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [5,5] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1x3_2_2_2_1 : Both (rowsShape [6,3,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1x3_3_2_1_1 : Both (rowsShape [6,3,1]) (five 3 3 2 1 1) :=
  five_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1x3_3_2_2 : SomeSign (rowsShape [6,3,1]) (five 3 3 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [6,3,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1x4_2_2_1_1 : Both (rowsShape [6,3,1]) (five 4 2 2 1 1) :=
  five_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_3_1x4_3_1_1_1 : Both (rowsShape [6,3,1]) (five 4 3 1 1 1) :=
  five_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_4x3_3_3_1 : SomeSign (rowsShape [6,4]) (five 3 3 3 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=10) [6,4] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom6_4x3_3_3_1
end
end KiwiLean.S0047.FiniteCore
