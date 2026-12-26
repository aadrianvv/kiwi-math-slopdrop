import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom22_1111 : SomeSign (rowsShape [2,2]) (four 1 1 1 1) :=
  four_single (n:=4) [2,2] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom3211_2221 : Both (rowsShape [3,2,1,1]) (four 2 2 2 1) :=
  four_double (n:=7) [3,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom421_2221 : Both (rowsShape [4,2,1]) (four 2 2 2 1) :=
  four_double (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom3311_2222 : SomeSign (rowsShape [3,3,1,1]) (four 2 2 2 2) :=
  four_single (n:=8) [3,3,1,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom332_2222 : SomeSign (rowsShape [3,3,2]) (four 2 2 2 2) :=
  four_single (n:=8) [3,3,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom431_2222 : SomeSign (rowsShape [4,3,1]) (four 2 2 2 2) :=
  four_single (n:=8) [4,3,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom44_2222 : SomeSign (rowsShape [4,4]) (four 2 2 2 2) :=
  four_single (n:=8) [4,4] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom521_2222 : SomeSign (rowsShape [5,2,1]) (four 2 2 2 2) :=
  four_single (n:=8) [5,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom521_3311 : Both (rowsShape [5,2,1]) (four 3 3 1 1) :=
  four_double (n:=8) [5,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom32211_3222 : Both (rowsShape [3,2,2,1,1]) (four 3 2 2 2) :=
  four_double (n:=9) [3,2,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom42111_3222 : Both (rowsShape [4,2,1,1,1]) (four 3 2 2 2) :=
  four_double (n:=9) [4,2,1,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom5211_3222 : Both (rowsShape [5,2,1,1]) (four 3 2 2 2) :=
  four_double (n:=9) [5,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom5311_4411 : Both (rowsShape [5,3,1,1]) (four 4 4 1 1) :=
  four_double (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom532_3322 : Both (rowsShape [5,3,2]) (four 3 3 2 2) :=
  four_double (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom631_3322 : Both (rowsShape [6,3,1]) (four 3 3 2 2) :=
  four_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom631_3331 : Both (rowsShape [6,3,1]) (four 3 3 3 1) :=
  four_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom631_4222 : Both (rowsShape [6,3,1]) (four 4 2 2 2) :=
  four_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom631_4411 : Both (rowsShape [6,3,1]) (four 4 4 1 1) :=
  four_double (n:=10) [6,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms atom631_4411
end
end KiwiLean.S0047.FiniteCore
