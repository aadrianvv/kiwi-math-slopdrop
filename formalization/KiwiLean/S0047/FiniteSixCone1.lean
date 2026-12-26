import KiwiLean.S0047.FiniteSixAtoms

/-! Small signed packets for decompositions at height six. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem sixAtom4_3_2_1_1x2_2_2_2_2_1 : Both (rowsShape [4,3,2,1,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [4,3,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_3_3_1x2_2_2_2_2_1 : Both (rowsShape [4,3,3,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [4,3,3,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2_1x2_2_2_2_2_1 : Both (rowsShape [4,4,2,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [4,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2_1x3_2_2_2_1_1 : Both (rowsShape [4,4,2,1]) (six 3 2 2 2 1 1) :=
  six_double (n:=11) [4,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom4_4_2_1x3_3_2_1_1_1 : Both (rowsShape [4,4,2,1]) (six 3 3 2 1 1 1) :=
  six_double (n:=11) [4,4,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2_1x2_2_2_2_2_1 : Both (rowsShape [5,3,2,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [5,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_3_2_1x3_3_2_1_1_1 : Both (rowsShape [5,3,2,1]) (six 3 3 2 1 1 1) :=
  six_double (n:=11) [5,3,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_1_1x2_2_2_2_2_1 : Both (rowsShape [5,4,1,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [5,4,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom5_4_2x2_2_2_2_2_1 : Both (rowsShape [5,4,2]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [5,4,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_1_1_1x2_2_2_2_2_1 : Both (rowsShape [6,2,1,1,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [6,2,1,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_2_2_1x2_2_2_2_2_1 : Both (rowsShape [6,2,2,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [6,2,2,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_1_1x2_2_2_2_2_1 : Both (rowsShape [6,3,1,1]) (six 2 2 2 2 2 1) :=
  six_double (n:=11) [6,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_1_1x3_2_2_2_1_1 : Both (rowsShape [6,3,1,1]) (six 3 2 2 2 1 1) :=
  six_double (n:=11) [6,3,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_3_2x3_2_2_2_1_1 : Both (rowsShape [6,3,2]) (six 3 2 2 2 1 1) :=
  six_double (n:=11) [6,3,2] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1x3_3_2_1_1_1 : Both (rowsShape [6,4,1]) (six 3 3 2 1 1 1) :=
  six_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1x4_2_2_1_1_1 : Both (rowsShape [6,4,1]) (six 4 2 2 1 1 1) :=
  six_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1x4_3_1_1_1_1 : Both (rowsShape [6,4,1]) (six 4 3 1 1 1 1) :=
  six_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom6_4_1x5_2_1_1_1_1 : Both (rowsShape [6,4,1]) (six 5 2 1 1 1 1) :=
  six_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem sixAtom7_2_1_1x3_3_2_1_1_1 : Both (rowsShape [7,2,1,1]) (six 3 3 2 1 1 1) :=
  six_double (n:=11) [7,2,1,1] (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms sixAtom7_2_1_1x3_3_2_1_1_1
end
end KiwiLean.S0047.FiniteCore
