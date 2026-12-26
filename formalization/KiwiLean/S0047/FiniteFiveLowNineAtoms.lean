import KiwiLean.S0047.FiniteFivePadded

/-! Small signed packets for the lower five-row boundary. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom2_1x1_1_1 : SomeSign (rowsShape [2,1]) (five 1 1 1 0 0) :=
  five_pad_three (n:=3) [2,1] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom2_2x1_1_1_1 : SomeSign (rowsShape [2,2]) (five 1 1 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=4) [2,2] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2x2_1_1_1 : SomeSign (rowsShape [3,2]) (five 2 1 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=5) [3,2] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_1x2_2_1_1 : SomeSign (rowsShape [3,2,1]) (five 2 2 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=6) [3,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3x3_1_1_1 : SomeSign (rowsShape [3,3]) (five 3 1 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=6) [3,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_1_1x2_2_1_1 : SomeSign (rowsShape [4,1,1]) (five 2 2 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=6) [4,1,1] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2x2_2_2 : SomeSign (rowsShape [4,2]) (five 2 2 2 0 0) :=
  five_pad_three (n:=6) [4,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_1_1x3_1_1_1_1 : Both (rowsShape [3,2,1,1]) (five 3 1 1 1 1) :=
  five_double (n:=7) [3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2x3_1_1_1_1 : Both (rowsShape [3,2,2]) (five 3 1 1 1 1) :=
  five_double (n:=7) [3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1x2_2_1_1_1 : SomeSign (rowsShape [3,3,1]) (five 2 2 1 1 1) :=
  five_single (n:=7) [3,3,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1x2_2_2_1 : SomeSign (rowsShape [3,3,1]) (five 2 2 2 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=7) [3,3,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_1_1_1x2_2_1_1_1 : Both (rowsShape [4,1,1,1]) (five 2 2 1 1 1) :=
  five_double (n:=7) [4,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1x2_2_2_1 : SomeSign (rowsShape [4,2,1]) (five 2 2 2 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=7) [4,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1x3_1_1_1_1 : Both (rowsShape [4,2,1]) (five 3 1 1 1 1) :=
  five_double (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3x2_2_2_1 : SomeSign (rowsShape [4,3]) (five 2 2 2 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=7) [4,3] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3x3_2_1_1 : SomeSign (rowsShape [4,3]) (five 3 2 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=7) [4,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_1x2_2_2_2 : SomeSign (rowsShape [3,2,2,1]) (five 2 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [3,2,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_1x3_2_1_1_1 : Both (rowsShape [3,2,2,1]) (five 3 2 1 1 1) :=
  five_double (n:=8) [3,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_1x4_1_1_1_1 : Both (rowsShape [3,2,2,1]) (five 4 1 1 1 1) :=
  five_double (n:=8) [3,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1x2_2_2_1_1 : SomeSign (rowsShape [3,3,1,1]) (five 2 2 2 1 1) :=
  five_single (n:=8) [3,3,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1x2_2_2_2 : SomeSign (rowsShape [3,3,1,1]) (five 2 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [3,3,1,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1x3_2_1_1_1 : Both (rowsShape [3,3,1,1]) (five 3 2 1 1 1) :=
  five_double (n:=8) [3,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1x4_1_1_1_1 : Both (rowsShape [3,3,1,1]) (five 4 1 1 1 1) :=
  five_double (n:=8) [3,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2x2_2_2_2 : SomeSign (rowsShape [3,3,2]) (five 2 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [3,3,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2x3_2_1_1_1 : Both (rowsShape [3,3,2]) (five 3 2 1 1 1) :=
  five_double (n:=8) [3,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2x3_3_1_1 : SomeSign (rowsShape [3,3,2]) (five 3 3 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [3,3,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2x4_1_1_1_1 : Both (rowsShape [3,3,2]) (five 4 1 1 1 1) :=
  five_double (n:=8) [3,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2x2_2_2_1_1 : SomeSign (rowsShape [4,2,2]) (five 2 2 2 1 1) :=
  five_single (n:=8) [4,2,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2x2_2_2_2 : SomeSign (rowsShape [4,2,2]) (five 2 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [4,2,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2x3_2_1_1_1 : Both (rowsShape [4,2,2]) (five 3 2 1 1 1) :=
  five_double (n:=8) [4,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2x4_1_1_1_1 : Both (rowsShape [4,2,2]) (five 4 1 1 1 1) :=
  five_double (n:=8) [4,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1x2_2_2_2 : SomeSign (rowsShape [4,3,1]) (five 2 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [4,3,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1x3_2_1_1_1 : Both (rowsShape [4,3,1]) (five 3 2 1 1 1) :=
  five_double (n:=8) [4,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1x4_1_1_1_1 : Both (rowsShape [4,3,1]) (five 4 1 1 1 1) :=
  five_double (n:=8) [4,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4x3_3_1_1 : SomeSign (rowsShape [4,4]) (five 3 3 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [4,4] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1x2_2_2_2 : SomeSign (rowsShape [5,2,1]) (five 2 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [5,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1x3_2_1_1_1 : Both (rowsShape [5,2,1]) (five 3 2 1 1 1) :=
  five_double (n:=8) [5,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1x4_1_1_1_1 : Both (rowsShape [5,2,1]) (five 4 1 1 1 1) :=
  five_double (n:=8) [5,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3x3_3_1_1 : SomeSign (rowsShape [5,3]) (five 3 3 1 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=8) [5,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_1_1x3_2_2_1_1 : Both (rowsShape [3,2,2,1,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [3,2,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_2x3_2_2_1_1 : Both (rowsShape [3,2,2,2]) (five 3 2 2 1 1) :=
  five_double (n:=9) [3,2,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_2x3_3_1_1_1 : Both (rowsShape [3,2,2,2]) (five 3 3 1 1 1) :=
  five_double (n:=9) [3,2,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1_1x3_2_2_1_1 : Both (rowsShape [3,3,1,1,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [3,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1_1x3_3_1_1_1 : Both (rowsShape [3,3,1,1,1]) (five 3 3 1 1 1) :=
  five_double (n:=9) [3,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1_1_1x4_2_1_1_1 : Both (rowsShape [3,3,1,1,1]) (five 4 2 1 1 1) :=
  five_double (n:=9) [3,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1x3_3_1_1_1 : Both (rowsShape [3,3,2,1]) (five 3 3 1 1 1) :=
  five_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1x4_2_1_1_1 : Both (rowsShape [3,3,2,1]) (five 4 2 1 1 1) :=
  five_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1x5_1_1_1_1 : Both (rowsShape [3,3,2,1]) (five 5 1 1 1 1) :=
  five_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3x3_2_2_2 : SomeSign (rowsShape [3,3,3]) (five 3 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=9) [3,3,3] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3x3_3_3 : SomeSign (rowsShape [3,3,3]) (five 3 3 3 0 0) :=
  five_pad_three (n:=9) [3,3,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1_1_1x3_2_2_1_1 : Both (rowsShape [4,2,1,1,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [4,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1_1_1x3_3_1_1_1 : Both (rowsShape [4,2,1,1,1]) (five 3 3 1 1 1) :=
  five_double (n:=9) [4,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1_1_1x4_2_1_1_1 : Both (rowsShape [4,2,1,1,1]) (five 4 2 1 1 1) :=
  five_double (n:=9) [4,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_1x3_2_2_1_1 : Both (rowsShape [4,2,2,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_1x4_2_1_1_1 : Both (rowsShape [4,2,2,1]) (five 4 2 1 1 1) :=
  five_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_1x5_1_1_1_1 : Both (rowsShape [4,2,2,1]) (five 5 1 1 1 1) :=
  five_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1_1x4_2_1_1_1 : Both (rowsShape [4,3,1,1]) (five 4 2 1 1 1) :=
  five_double (n:=9) [4,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2x3_2_2_2 : SomeSign (rowsShape [4,3,2]) (five 3 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=9) [4,3,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2x3_3_1_1_1 : Both (rowsShape [4,3,2]) (five 3 3 1 1 1) :=
  five_double (n:=9) [4,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2x3_3_2_1 : SomeSign (rowsShape [4,3,2]) (five 3 3 2 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=9) [4,3,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1x3_2_2_1_1 : Both (rowsShape [4,4,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [4,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1x3_3_1_1_1 : SomeSign (rowsShape [4,4,1]) (five 3 3 1 1 1) :=
  five_single (n:=9) [4,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1x3_3_2_1 : SomeSign (rowsShape [4,4,1]) (five 3 3 2 1 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=9) [4,4,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_2x3_2_2_1_1 : Both (rowsShape [5,2,2]) (five 3 2 2 1 1) :=
  five_double (n:=9) [5,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_2x3_3_1_1_1 : Both (rowsShape [5,2,2]) (five 3 3 1 1 1) :=
  five_double (n:=9) [5,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_1x3_2_2_1_1 : Both (rowsShape [5,3,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [5,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_1x3_3_1_1_1 : Both (rowsShape [5,3,1]) (five 3 3 1 1 1) :=
  five_double (n:=9) [5,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4x3_2_2_2 : SomeSign (rowsShape [5,4]) (five 3 2 2 2 0) := by
  rw [five_pad_four (by decide) (by decide) (by decide)]
  exact four_single (n:=9) [5,4] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_2_1x3_3_1_1_1 : SomeSign (rowsShape [6,2,1]) (five 3 3 1 1 1) :=
  five_single (n:=9) [6,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom6_2_1x3_3_1_1_1
end
end KiwiLean.S0047.FiniteCore
