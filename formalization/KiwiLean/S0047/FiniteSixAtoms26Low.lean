import KiwiLean.S0047.FiniteSixAtoms

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom1x1 : SomeSign (rowsShape [1]) (six 1 0 0 0 0 0) :=
  six_single (n:=1) [1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom2x2 : SomeSign (rowsShape [2]) (six 2 0 0 0 0 0) :=
  six_single (n:=2) [2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom2_1x1_1_1 : SomeSign (rowsShape [2,1]) (six 1 1 1 0 0 0) :=
  six_single (n:=3) [2,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom2_1x2_1 : SomeSign (rowsShape [2,1]) (six 2 1 0 0 0 0) :=
  six_single (n:=3) [2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3x3 : SomeSign (rowsShape [3]) (six 3 0 0 0 0 0) :=
  six_single (n:=3) [3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom2_2x1_1_1_1 : SomeSign (rowsShape [2,2]) (six 1 1 1 1 0 0) :=
  six_single (n:=4) [2,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom2_2x2_2 : SomeSign (rowsShape [2,2]) (six 2 2 0 0 0 0) :=
  six_single (n:=4) [2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_1x2_1_1 : SomeSign (rowsShape [3,1]) (six 2 1 1 0 0 0) :=
  six_single (n:=4) [3,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_1x2_2 : SomeSign (rowsShape [3,1]) (six 2 2 0 0 0 0) :=
  six_single (n:=4) [3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_1x3_1 : SomeSign (rowsShape [3,1]) (six 3 1 0 0 0 0) :=
  six_single (n:=4) [3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4x4 : SomeSign (rowsShape [4]) (six 4 0 0 0 0 0) :=
  six_single (n:=4) [4] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_1_1x1_1_1_1_1 : SomeSign (rowsShape [3,1,1]) (six 1 1 1 1 1 0) :=
  six_single (n:=5) [3,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_1_1x2_1_1_1 : SomeSign (rowsShape [3,1,1]) (six 2 1 1 1 0 0) :=
  six_single (n:=5) [3,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_1_1x2_2_1 : SomeSign (rowsShape [3,1,1]) (six 2 2 1 0 0 0) :=
  six_single (n:=5) [3,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2x2_1_1_1 : SomeSign (rowsShape [3,2]) (six 2 1 1 1 0 0) :=
  six_single (n:=5) [3,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2x2_2_1 : SomeSign (rowsShape [3,2]) (six 2 2 1 0 0 0) :=
  six_single (n:=5) [3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2x3_1_1 : SomeSign (rowsShape [3,2]) (six 3 1 1 0 0 0) :=
  six_single (n:=5) [3,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2x3_2 : SomeSign (rowsShape [3,2]) (six 3 2 0 0 0 0) :=
  six_single (n:=5) [3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2x4_1 : SomeSign (rowsShape [3,2]) (six 4 1 0 0 0 0) :=
  six_single (n:=5) [3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_1x3_1_1 : SomeSign (rowsShape [4,1]) (six 3 1 1 0 0 0) :=
  six_single (n:=5) [4,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_1x3_2 : SomeSign (rowsShape [4,1]) (six 3 2 0 0 0 0) :=
  six_single (n:=5) [4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2_1x1_1_1_1_1_1 : SomeSign (rowsShape [3,2,1]) (six 1 1 1 1 1 1) :=
  six_single (n:=6) [3,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2_1x2_1_1_1_1 : SomeSign (rowsShape [3,2,1]) (six 2 1 1 1 1 0) :=
  six_single (n:=6) [3,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3x2_2_2 : SomeSign (rowsShape [3,3]) (six 2 2 2 0 0 0) :=
  six_single (n:=6) [3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3x3_1_1_1 : SomeSign (rowsShape [3,3]) (six 3 1 1 1 0 0) :=
  six_single (n:=6) [3,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3x4_2 : SomeSign (rowsShape [3,3]) (six 4 2 0 0 0 0) :=
  six_single (n:=6) [3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_1_1x2_2_1_1 : SomeSign (rowsShape [4,1,1]) (six 2 2 1 1 0 0) :=
  six_single (n:=6) [4,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2x2_2_2 : SomeSign (rowsShape [4,2]) (six 2 2 2 0 0 0) :=
  six_single (n:=6) [4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2x3_1_1_1 : SomeSign (rowsShape [4,2]) (six 3 1 1 1 0 0) :=
  six_single (n:=6) [4,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2x4_1_1 : SomeSign (rowsShape [4,2]) (six 4 1 1 0 0 0) :=
  six_single (n:=6) [4,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2_2x2_2_1_1_1 : SomeSign (rowsShape [3,2,2]) (six 2 2 1 1 1 0) :=
  six_single (n:=7) [3,2,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1x2_1_1_1_1_1 : SomeSign (rowsShape [3,3,1]) (six 2 1 1 1 1 1) :=
  six_single (n:=7) [3,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1x2_2_1_1_1 : SomeSign (rowsShape [3,3,1]) (six 2 2 1 1 1 0) :=
  six_single (n:=7) [3,3,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1x2_2_2_1 : SomeSign (rowsShape [3,3,1]) (six 2 2 2 1 0 0) :=
  six_single (n:=7) [3,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1x3_1_1_1_1 : SomeSign (rowsShape [3,3,1]) (six 3 1 1 1 1 0) :=
  six_single (n:=7) [3,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_1x2_1_1_1_1_1 : SomeSign (rowsShape [4,2,1]) (six 2 1 1 1 1 1) :=
  six_single (n:=7) [4,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_1x2_2_1_1_1 : SomeSign (rowsShape [4,2,1]) (six 2 2 1 1 1 0) :=
  six_single (n:=7) [4,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3x2_2_2_1 : SomeSign (rowsShape [4,3]) (six 2 2 2 1 0 0) :=
  six_single (n:=7) [4,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3x3_2_1_1 : SomeSign (rowsShape [4,3]) (six 3 2 1 1 0 0) :=
  six_single (n:=7) [4,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3x3_2_2 : SomeSign (rowsShape [4,3]) (six 3 2 2 0 0 0) :=
  six_single (n:=7) [4,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3x3_3_1 : SomeSign (rowsShape [4,3]) (six 3 3 1 0 0 0) :=
  six_single (n:=7) [4,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3x4_1_1_1 : SomeSign (rowsShape [4,3]) (six 4 1 1 1 0 0) :=
  six_single (n:=7) [4,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2x3_2_2 : SomeSign (rowsShape [5,2]) (six 3 2 2 0 0 0) :=
  six_single (n:=7) [5,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2x4_1_1_1 : SomeSign (rowsShape [5,2]) (six 4 1 1 1 0 0) :=
  six_single (n:=7) [5,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_2_2_1x2_2_2_1_1 : SomeSign (rowsShape [3,2,2,1]) (six 2 2 2 1 1 0) :=
  six_single (n:=8) [3,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1_1x2_2_2_1_1 : SomeSign (rowsShape [3,3,1,1]) (six 2 2 2 1 1 0) :=
  six_single (n:=8) [3,3,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1_1x2_2_2_2 : SomeSign (rowsShape [3,3,1,1]) (six 2 2 2 2 0 0) :=
  six_single (n:=8) [3,3,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2x2_2_1_1_1_1 : Both (rowsShape [3,3,2]) (six 2 2 1 1 1 1) :=
  six_double (n:=8) [3,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2x2_2_2_1_1 : SomeSign (rowsShape [3,3,2]) (six 2 2 2 1 1 0) :=
  six_single (n:=8) [3,3,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2x2_2_2_2 : SomeSign (rowsShape [3,3,2]) (six 2 2 2 2 0 0) :=
  six_single (n:=8) [3,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2x3_1_1_1_1_1 : SomeSign (rowsShape [3,3,2]) (six 3 1 1 1 1 1) :=
  six_single (n:=8) [3,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2x2_2_2_1_1 : SomeSign (rowsShape [4,2,2]) (six 2 2 2 1 1 0) :=
  six_single (n:=8) [4,2,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2x2_2_2_2 : SomeSign (rowsShape [4,2,2]) (six 2 2 2 2 0 0) :=
  six_single (n:=8) [4,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1x2_2_2_1_1 : SomeSign (rowsShape [4,3,1]) (six 2 2 2 1 1 0) :=
  six_single (n:=8) [4,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1x2_2_2_2 : SomeSign (rowsShape [4,3,1]) (six 2 2 2 2 0 0) :=
  six_single (n:=8) [4,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1x3_3_1_1 : SomeSign (rowsShape [4,3,1]) (six 3 3 1 1 0 0) :=
  six_single (n:=8) [4,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4x2_2_2_2 : SomeSign (rowsShape [4,4]) (six 2 2 2 2 0 0) :=
  six_single (n:=8) [4,4] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4x3_3_1_1 : SomeSign (rowsShape [4,4]) (six 3 3 1 1 0 0) :=
  six_single (n:=8) [4,4] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4x4_2_2 : SomeSign (rowsShape [4,4]) (six 4 2 2 0 0 0) :=
  six_single (n:=8) [4,4] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4x4_4 : SomeSign (rowsShape [4,4]) (six 4 4 0 0 0 0) :=
  six_single (n:=8) [4,4] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4x5_1_1_1 : SomeSign (rowsShape [4,4]) (six 5 1 1 1 0 0) :=
  six_single (n:=8) [4,4] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_1x2_2_2_1_1 : SomeSign (rowsShape [5,2,1]) (six 2 2 2 1 1 0) :=
  six_single (n:=8) [5,2,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_1x2_2_2_2 : SomeSign (rowsShape [5,2,1]) (six 2 2 2 2 0 0) :=
  six_single (n:=8) [5,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3x3_3_1_1 : SomeSign (rowsShape [5,3]) (six 3 3 1 1 0 0) :=
  six_single (n:=8) [5,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3x3_3_2 : SomeSign (rowsShape [5,3]) (six 3 3 2 0 0 0) :=
  six_single (n:=8) [5,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1_1_1x3_2_1_1_1_1 : Both (rowsShape [3,3,1,1,1]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [3,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1x2_2_2_2_1 : SomeSign (rowsShape [3,3,2,1]) (six 2 2 2 2 1 0) :=
  six_single (n:=9) [3,3,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1x3_2_1_1_1_1 : Both (rowsShape [3,3,2,1]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1x4_1_1_1_1_1 : Both (rowsShape [3,3,2,1]) (six 4 1 1 1 1 1) :=
  six_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3x3_2_2_2 : SomeSign (rowsShape [3,3,3]) (six 3 2 2 2 0 0) :=
  six_single (n:=9) [3,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3x3_3_3 : SomeSign (rowsShape [3,3,3]) (six 3 3 3 0 0 0) :=
  six_single (n:=9) [3,3,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_1x3_2_1_1_1_1 : Both (rowsShape [4,2,2,1]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_1x4_1_1_1_1_1 : Both (rowsShape [4,2,2,1]) (six 4 1 1 1 1 1) :=
  six_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2x2_2_2_2_1 : SomeSign (rowsShape [4,3,2]) (six 2 2 2 2 1 0) :=
  six_single (n:=9) [4,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2x3_2_1_1_1_1 : Both (rowsShape [4,3,2]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [4,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2x3_3_1_1_1 : SomeSign (rowsShape [4,3,2]) (six 3 3 1 1 1 0) :=
  six_single (n:=9) [4,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1x2_2_2_1_1_1 : SomeSign (rowsShape [4,4,1]) (six 2 2 2 1 1 1) :=
  six_single (n:=9) [4,4,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1x2_2_2_2_1 : SomeSign (rowsShape [4,4,1]) (six 2 2 2 2 1 0) :=
  six_single (n:=9) [4,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1x3_3_1_1_1 : SomeSign (rowsShape [4,4,1]) (six 3 3 1 1 1 0) :=
  six_single (n:=9) [4,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_2x2_2_2_1_1_1 : SomeSign (rowsShape [5,2,2]) (six 2 2 2 1 1 1) :=
  six_single (n:=9) [5,2,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_2x3_2_1_1_1_1 : Both (rowsShape [5,2,2]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [5,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1x2_2_2_1_1_1 : SomeSign (rowsShape [5,3,1]) (six 2 2 2 1 1 1) :=
  six_single (n:=9) [5,3,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1x2_2_2_2_1 : SomeSign (rowsShape [5,3,1]) (six 2 2 2 2 1 0) :=
  six_single (n:=9) [5,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4x3_2_2_2 : SomeSign (rowsShape [5,4]) (six 3 2 2 2 0 0) :=
  six_single (n:=9) [5,4] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4x3_3_2_1 : SomeSign (rowsShape [5,4]) (six 3 3 2 1 0 0) :=
  six_single (n:=9) [5,4] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4x3_3_3 : SomeSign (rowsShape [5,4]) (six 3 3 3 0 0 0) :=
  six_single (n:=9) [5,4] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4x4_4_1 : SomeSign (rowsShape [5,4]) (six 4 4 1 0 0 0) :=
  six_single (n:=9) [5,4] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1_1x2_2_2_2_1_1 : Both (rowsShape [3,3,2,1,1]) (six 2 2 2 2 1 1) :=
  six_double (n:=10) [3,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1_1x3_3_1_1_1_1 : Both (rowsShape [3,3,2,1,1]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [3,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_2x2_2_2_2_2 : SomeSign (rowsShape [3,3,2,2]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [3,3,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_2x3_2_2_1_1_1 : Both (rowsShape [3,3,2,2]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [3,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_2x4_2_1_1_1_1 : Both (rowsShape [3,3,2,2]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [3,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_1x3_2_2_1_1_1 : Both (rowsShape [3,3,3,1]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [3,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_1x3_3_1_1_1_1 : Both (rowsShape [3,3,3,1]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [3,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_1x3_3_2_2 : SomeSign (rowsShape [3,3,3,1]) (six 3 3 2 2 0 0) :=
  six_single (n:=10) [3,3,3,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_3_1x4_2_1_1_1_1 : Both (rowsShape [3,3,3,1]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [3,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_1_1x2_2_2_2_2 : SomeSign (rowsShape [4,2,2,1,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [4,2,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_2x3_2_2_1_1_1 : Both (rowsShape [4,2,2,2]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [4,2,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_2x3_3_1_1_1_1 : Both (rowsShape [4,2,2,2]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [4,2,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_2x4_2_1_1_1_1 : Both (rowsShape [4,2,2,2]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [4,2,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1_1_1x2_2_2_2_1_1 : Both (rowsShape [4,3,1,1,1]) (six 2 2 2 2 1 1) :=
  six_double (n:=10) [4,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1_1_1x3_2_2_1_1_1 : Both (rowsShape [4,3,1,1,1]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [4,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1_1_1x3_3_1_1_1_1 : Both (rowsShape [4,3,1,1,1]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [4,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1_1_1x4_2_1_1_1_1 : Both (rowsShape [4,3,1,1,1]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [4,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1x2_2_2_2_2 : SomeSign (rowsShape [4,3,2,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [4,3,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1x3_2_2_1_1_1 : Both (rowsShape [4,3,2,1]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1x3_3_1_1_1_1 : Both (rowsShape [4,3,2,1]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1x4_2_1_1_1_1 : Both (rowsShape [4,3,2,1]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1x5_1_1_1_1_1 : Both (rowsShape [4,3,2,1]) (six 5 1 1 1 1 1) :=
  six_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x2_2_2_2_1_1 : SomeSign (rowsShape [4,3,3]) (six 2 2 2 2 1 1) :=
  six_single (n:=10) [4,3,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x2_2_2_2_2 : SomeSign (rowsShape [4,3,3]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [4,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x3_2_2_1_1_1 : Both (rowsShape [4,3,3]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x3_3_1_1_1_1 : Both (rowsShape [4,3,3]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x3_3_2_1_1 : SomeSign (rowsShape [4,3,3]) (six 3 3 2 1 1 0) :=
  six_single (n:=10) [4,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x3_3_2_2 : SomeSign (rowsShape [4,3,3]) (six 3 3 2 2 0 0) :=
  six_single (n:=10) [4,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x3_3_3_1 : SomeSign (rowsShape [4,3,3]) (six 3 3 3 1 0 0) :=
  six_single (n:=10) [4,3,3] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x4_2_1_1_1_1 : Both (rowsShape [4,3,3]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3x4_2_2_2 : SomeSign (rowsShape [4,3,3]) (six 4 2 2 2 0 0) :=
  six_single (n:=10) [4,3,3] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1_1x2_2_2_2_1_1 : SomeSign (rowsShape [4,4,1,1]) (six 2 2 2 2 1 1) :=
  six_single (n:=10) [4,4,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_1_1x2_2_2_2_2 : SomeSign (rowsShape [4,4,1,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [4,4,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x2_2_2_2_1_1 : SomeSign (rowsShape [4,4,2]) (six 2 2 2 2 1 1) :=
  six_single (n:=10) [4,4,2] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x2_2_2_2_2 : SomeSign (rowsShape [4,4,2]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x3_3_1_1_1_1 : SomeSign (rowsShape [4,4,2]) (six 3 3 1 1 1 1) :=
  six_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x3_3_2_1_1 : SomeSign (rowsShape [4,4,2]) (six 3 3 2 1 1 0) :=
  six_single (n:=10) [4,4,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x4_2_1_1_1_1 : Both (rowsShape [4,4,2]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [4,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_2_1x2_2_2_2_2 : SomeSign (rowsShape [5,2,2,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [5,2,2,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1_1x2_2_2_2_2 : SomeSign (rowsShape [5,3,1,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [5,3,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2x2_2_2_2_2 : SomeSign (rowsShape [5,3,2]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [5,3,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2x3_2_2_1_1_1 : Both (rowsShape [5,3,2]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2x3_3_1_1_1_1 : Both (rowsShape [5,3,2]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2x4_2_1_1_1_1 : Both (rowsShape [5,3,2]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2x5_1_1_1_1_1 : Both (rowsShape [5,3,2]) (six 5 1 1 1 1 1) :=
  six_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_1x2_2_2_2_1_1 : SomeSign (rowsShape [5,4,1]) (six 2 2 2 2 1 1) :=
  six_single (n:=10) [5,4,1] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_1x2_2_2_2_2 : SomeSign (rowsShape [5,4,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [5,4,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_1x3_2_2_1_1_1 : Both (rowsShape [5,4,1]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_1x4_2_1_1_1_1 : Both (rowsShape [5,4,1]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5x3_3_3_1 : SomeSign (rowsShape [5,5]) (six 3 3 3 1 0 0) :=
  six_single (n:=10) [5,5] false (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_1_1x2_2_2_2_2 : SomeSign (rowsShape [6,2,1,1]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [6,2,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_2x2_2_2_2_2 : SomeSign (rowsShape [6,2,2]) (six 2 2 2 2 2 0) :=
  six_single (n:=10) [6,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom6_2_2x2_2_2_2_2
end
end KiwiLean.S0047.FiniteCore
