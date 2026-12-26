import KiwiLean.S0047.FiniteSixAtoms

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom4_3_3_1_1x2_2_2_2_2_2 : Both (rowsShape [4,3,3,1,1]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [4,3,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2_2x2_2_2_2_2_2 : Both (rowsShape [4,4,2,2]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [4,4,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2_1_1x2_2_2_2_2_2 : Both (rowsShape [5,3,2,1,1]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [5,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2_2x2_2_2_2_2_2 : Both (rowsShape [5,3,2,2]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [5,3,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_2_1x2_2_2_2_2_2 : Both (rowsShape [5,4,2,1]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [5,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_5_2x3_2_2_2_2_1 : Both (rowsShape [5,5,2]) (six 3 2 2 2 2 1) :=
  six_double (n:=12) [5,5,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_2_1_1x2_2_2_2_2_2 : Both (rowsShape [6,2,2,1,1]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [6,2,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_1_1_1x2_2_2_2_2_2 : Both (rowsShape [6,3,1,1,1]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [6,3,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_2_1x2_2_2_2_2_2 : Both (rowsShape [6,3,2,1]) (six 2 2 2 2 2 2) :=
  six_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_2_1x3_2_2_2_2_1 : Both (rowsShape [6,3,2,1]) (six 3 2 2 2 2 1) :=
  six_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_2_1x3_3_2_2_1_1 : Both (rowsShape [6,3,2,1]) (six 3 3 2 2 1 1) :=
  six_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_2_1x3_3_3_1_1_1 : Both (rowsShape [6,3,2,1]) (six 3 3 3 1 1 1) :=
  six_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1_1x3_2_2_2_2_1 : Both (rowsShape [6,4,1,1]) (six 3 2 2 2 2 1) :=
  six_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1_1x3_3_2_2_1_1 : Both (rowsShape [6,4,1,1]) (six 3 3 2 2 1 1) :=
  six_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1_1x3_3_3_1_1_1 : Both (rowsShape [6,4,1,1]) (six 3 3 3 1 1 1) :=
  six_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1_1x4_4_1_1_1_1 : Both (rowsShape [6,4,1,1]) (six 4 4 1 1 1 1) :=
  six_double (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_2x3_2_2_2_2_1 : Both (rowsShape [6,4,2]) (six 3 2 2 2 2 1) :=
  six_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_2x3_3_2_2_1_1 : Both (rowsShape [6,4,2]) (six 3 3 2 2 1 1) :=
  six_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_2x3_3_3_1_1_1 : Both (rowsShape [6,4,2]) (six 3 3 3 1 1 1) :=
  six_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_2x4_2_2_2_1_1 : Both (rowsShape [6,4,2]) (six 4 2 2 2 1 1) :=
  six_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5_1x3_3_2_2_1_1 : Both (rowsShape [6,5,1]) (six 3 3 2 2 1 1) :=
  six_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5_1x4_3_2_1_1_1 : Both (rowsShape [6,5,1]) (six 4 3 2 1 1 1) :=
  six_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5_1x4_4_1_1_1_1 : Both (rowsShape [6,5,1]) (six 4 4 1 1 1 1) :=
  six_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5_1x5_2_2_1_1_1 : Both (rowsShape [6,5,1]) (six 5 2 2 1 1 1) :=
  six_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_5_1x6_2_1_1_1_1 : Both (rowsShape [6,5,1]) (six 6 2 1 1 1 1) :=
  six_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_3_1_1x3_2_2_2_2_1 : Both (rowsShape [7,3,1,1]) (six 3 2 2 2 2 1) :=
  six_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_3_1_1x3_3_2_2_1_1 : Both (rowsShape [7,3,1,1]) (six 3 3 2 2 1 1) :=
  six_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_3_1_1x3_3_3_1_1_1 : Both (rowsShape [7,3,1,1]) (six 3 3 3 1 1 1) :=
  six_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_3_2x3_3_2_2_1_1 : Both (rowsShape [7,3,2]) (six 3 3 2 2 1 1) :=
  six_double (n:=12) [7,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_3_2x4_2_2_2_1_1 : Both (rowsShape [7,3,2]) (six 4 2 2 2 1 1) :=
  six_double (n:=12) [7,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_4_1x4_3_2_1_1_1 : Both (rowsShape [7,4,1]) (six 4 3 2 1 1 1) :=
  six_double (n:=12) [7,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_4_1x4_4_1_1_1_1 : Both (rowsShape [7,4,1]) (six 4 4 1 1 1 1) :=
  six_double (n:=12) [7,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_4_1x5_2_2_1_1_1 : Both (rowsShape [7,4,1]) (six 5 2 2 1 1 1) :=
  six_double (n:=12) [7,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom7_4_1x5_2_2_1_1_1
end
end KiwiLean.S0047.FiniteCore
