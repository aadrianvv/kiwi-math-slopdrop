import KiwiLean.S0047.FiniteSixAtoms

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom3_2_2_1x2_2_1_1_1_1 : Both (rowsShape [3,2,2,1]) (six 2 2 1 1 1 1) :=
  six_double (n:=8) [3,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_1_1x2_2_1_1_1_1 : Both (rowsShape [3,3,1,1]) (six 2 2 1 1 1 1) :=
  six_double (n:=8) [3,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_1_1x2_2_1_1_1_1 : Both (rowsShape [4,2,1,1]) (six 2 2 1 1 1 1) :=
  six_double (n:=8) [4,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_1_1x3_1_1_1_1_1 : Both (rowsShape [4,2,1,1]) (six 3 1 1 1 1 1) :=
  six_double (n:=8) [4,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2x2_2_1_1_1_1 : Both (rowsShape [4,2,2]) (six 2 2 1 1 1 1) :=
  six_double (n:=8) [4,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1x2_2_1_1_1_1 : Both (rowsShape [4,3,1]) (six 2 2 1 1 1 1) :=
  six_double (n:=8) [4,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom3_3_2_1x2_2_2_1_1_1 : Both (rowsShape [3,3,2,1]) (six 2 2 2 1 1 1) :=
  six_double (n:=9) [3,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_1_1_1x2_2_2_1_1_1 : Both (rowsShape [4,2,1,1,1]) (six 2 2 2 1 1 1) :=
  six_double (n:=9) [4,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_1x2_2_2_1_1_1 : Both (rowsShape [4,2,2,1]) (six 2 2 2 1 1 1) :=
  six_double (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1_1x2_2_2_1_1_1 : Both (rowsShape [4,3,1,1]) (six 2 2 2 1 1 1) :=
  six_double (n:=9) [4,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_1_1x4_1_1_1_1_1 : Both (rowsShape [4,3,1,1]) (six 4 1 1 1 1 1) :=
  six_double (n:=9) [4,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2x2_2_2_1_1_1 : Both (rowsShape [4,3,2]) (six 2 2 2 1 1 1) :=
  six_double (n:=9) [4,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2x4_1_1_1_1_1 : Both (rowsShape [4,3,2]) (six 4 1 1 1 1 1) :=
  six_double (n:=9) [4,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_1_1x2_2_2_1_1_1 : Both (rowsShape [5,2,1,1]) (six 2 2 2 1 1 1) :=
  six_double (n:=9) [5,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_2_1_1x3_2_1_1_1_1 : Both (rowsShape [5,2,1,1]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [5,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1x3_2_1_1_1_1 : Both (rowsShape [5,3,1]) (six 3 2 1 1 1 1) :=
  six_double (n:=9) [5,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_2_2_1_1x2_2_2_2_1_1 : Both (rowsShape [4,2,2,1,1]) (six 2 2 2 2 1 1) :=
  six_double (n:=10) [4,2,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_2_1x2_2_2_2_1_1 : Both (rowsShape [4,3,2,1]) (six 2 2 2 2 1 1) :=
  six_double (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2x3_2_2_1_1_1 : Both (rowsShape [4,4,2]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [4,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1_1x2_2_2_2_1_1 : Both (rowsShape [5,3,1,1]) (six 2 2 2 2 1 1) :=
  six_double (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_1_1x3_3_1_1_1_1 : Both (rowsShape [5,3,1,1]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2x2_2_2_2_1_1 : Both (rowsShape [5,3,2]) (six 2 2 2 2 1 1) :=
  six_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_1_1x3_2_2_1_1_1 : Both (rowsShape [6,2,1,1]) (six 3 2 2 1 1 1) :=
  six_double (n:=10) [6,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_1_1x3_3_1_1_1_1 : Both (rowsShape [6,2,1,1]) (six 3 3 1 1 1 1) :=
  six_double (n:=10) [6,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_1x4_2_1_1_1_1 : Both (rowsShape [6,3,1]) (six 4 2 1 1 1 1) :=
  six_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom6_3_1x4_2_1_1_1_1
end
end KiwiLean.S0047.FiniteCore
