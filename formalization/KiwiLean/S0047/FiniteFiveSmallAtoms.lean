import KiwiLean.S0047.FiniteFiveAtoms
import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem fiveAtom3_1_1x1_1_1_1_1 : SomeSign (rowsShape [3,1,1]) (five 1 1 1 1 1) :=
  five_single (n:=5) [3,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_1x2_1_1_1_1 : Both (rowsShape [3,2,1]) (five 2 1 1 1 1) :=
  five_double (n:=6) [3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_1_1x2_2_1_1_1 : Both (rowsShape [3,2,1,1]) (five 2 2 1 1 1) :=
  five_double (n:=7) [3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_1x3_1_1_1_1 : Both (rowsShape [3,3,1]) (five 3 1 1 1 1) :=
  five_double (n:=7) [3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1x2_2_1_1_1 : Both (rowsShape [4,2,1]) (five 2 2 1 1 1) :=
  five_double (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_1x2_2_2_1_1 : Both (rowsShape [3,2,2,1]) (five 2 2 2 1 1) :=
  five_double (n:=8) [3,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2x2_2_2_1_1 : SomeSign (rowsShape [3,3,2]) (five 2 2 2 1 1) :=
  five_single (n:=8) [3,3,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1_1x2_2_2_1_1 : Both (rowsShape [4,2,1,1]) (five 2 2 2 1 1) :=
  five_double (n:=8) [4,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1x2_2_2_1_1 : Both (rowsShape [4,3,1]) (five 2 2 2 1 1) :=
  five_double (n:=8) [4,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4x2_2_2_2 : SomeSign (rowsShape [4,4]) (five 2 2 2 2 0) := by
  have E : five 2 2 2 2 0 = four 2 2 2 2 := by
    apply eq_of_rows
    intro i
    rw [five_row (by decide) (by decide) (by decide) (by decide),
      four_row (by decide) (by decide) (by decide)]
    split_ifs <;> omega
  rw [E]
  exact four_single (n:=8) [4,4] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1x2_2_2_1_1 : SomeSign (rowsShape [5,2,1]) (five 2 2 2 1 1) :=
  five_single (n:=8) [5,2,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_2_2_1_1x2_2_2_2_1 : Both (rowsShape [3,2,2,1,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [3,2,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1x2_2_2_2_1 : Both (rowsShape [3,3,2,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1x3_2_2_1_1 : Both (rowsShape [3,3,2,1]) (five 3 2 2 1 1) :=
  five_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3x3_3_1_1_1 : Both (rowsShape [3,3,3]) (five 3 3 1 1 1) :=
  five_double (n:=9) [3,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_1_1_1x2_2_2_2_1 : Both (rowsShape [4,2,1,1,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [4,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_1x2_2_2_2_1 : Both (rowsShape [4,2,2,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_1x3_3_1_1_1 : Both (rowsShape [4,2,2,1]) (five 3 3 1 1 1) :=
  five_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1_1x2_2_2_2_1 : Both (rowsShape [4,3,1,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [4,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_1_1x3_3_1_1_1 : Both (rowsShape [4,3,1,1]) (five 3 3 1 1 1) :=
  five_double (n:=9) [4,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2x2_2_2_2_1 : Both (rowsShape [4,3,2]) (five 2 2 2 2 1) :=
  five_double (n:=9) [4,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2x3_2_2_1_1 : Both (rowsShape [4,3,2]) (five 3 2 2 1 1) :=
  five_double (n:=9) [4,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1x2_2_2_2_1 : SomeSign (rowsShape [4,4,1]) (five 2 2 2 2 1) :=
  five_single (n:=9) [4,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_1_1x2_2_2_2_1 : Both (rowsShape [5,2,1,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [5,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_2x2_2_2_2_1 : SomeSign (rowsShape [5,2,2]) (five 2 2 2 2 1) :=
  five_single (n:=9) [5,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_1x2_2_2_2_1 : Both (rowsShape [5,3,1]) (five 2 2 2 2 1) :=
  five_double (n:=9) [5,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_1_1x2_2_2_2_2 : SomeSign (rowsShape [3,3,2,1,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [3,3,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_2_2x2_2_2_2_2 : SomeSign (rowsShape [3,3,2,2]) (five 2 2 2 2 2) :=
  five_single (n:=10) [3,3,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3_1x2_2_2_2_2 : SomeSign (rowsShape [3,3,3,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [3,3,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom3_3_3_1x3_2_2_2_1 : Both (rowsShape [3,3,3,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [3,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_1_1x2_2_2_2_2 : SomeSign (rowsShape [4,2,2,1,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [4,2,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_2_2_2x2_2_2_2_2 : SomeSign (rowsShape [4,2,2,2]) (five 2 2 2 2 2) :=
  five_single (n:=10) [4,2,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_2_1x2_2_2_2_2 : Both (rowsShape [4,3,2,1]) (five 2 2 2 2 2) :=
  five_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x2_2_2_2_2 : SomeSign (rowsShape [4,3,3]) (five 2 2 2 2 2) :=
  five_single (n:=10) [4,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_3_3x3_2_2_2_1 : Both (rowsShape [4,3,3]) (five 3 2 2 2 1) :=
  five_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_1_1x2_2_2_2_2 : SomeSign (rowsShape [4,4,1,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [4,4,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom4_4_2x2_2_2_2_2 : SomeSign (rowsShape [4,4,2]) (five 2 2 2 2 2) :=
  five_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_2_2_1x2_2_2_2_2 : SomeSign (rowsShape [5,2,2,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [5,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_1_1x2_2_2_2_2 : Both (rowsShape [5,3,1,1]) (five 2 2 2 2 2) :=
  five_double (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_3_2x2_2_2_2_2 : SomeSign (rowsShape [5,3,2]) (five 2 2 2 2 2) :=
  five_single (n:=10) [5,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_1x2_2_2_2_2 : SomeSign (rowsShape [5,4,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [5,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_1x3_2_2_2_1 : Both (rowsShape [5,4,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_1x3_3_2_1_1 : Both (rowsShape [5,4,1]) (five 3 3 2 1 1) :=
  five_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom5_4_1x4_2_2_1_1 : Both (rowsShape [5,4,1]) (five 4 2 2 1 1) :=
  five_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_2_1_1x2_2_2_2_2 : SomeSign (rowsShape [6,2,1,1]) (five 2 2 2 2 2) :=
  five_single (n:=10) [6,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_2_1_1x3_2_2_2_1 : Both (rowsShape [6,2,1,1]) (five 3 2 2 2 1) :=
  five_double (n:=10) [6,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem fiveAtom6_2_2x2_2_2_2_2 : SomeSign (rowsShape [6,2,2]) (five 2 2 2 2 2) :=
  five_single (n:=10) [6,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms fiveAtom6_2_2x2_2_2_2_2
end
end KiwiLean.S0047.FiniteCore
