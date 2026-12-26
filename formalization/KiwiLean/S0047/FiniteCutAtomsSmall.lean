import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom32_2111 : SomeSign (rowsShape [3,2]) (four 2 1 1 1) :=
  four_single (n:=5) [3,2] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom33_3111 : SomeSign (rowsShape [3,3]) (four 3 1 1 1) :=
  four_single (n:=6) [3,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom331_3211 : Both (rowsShape [3,3,1]) (four 3 2 1 1) :=
  four_double (n:=7) [3,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom421_3211 : Both (rowsShape [4,2,1]) (four 3 2 1 1) :=
  four_double (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom421_4111 : Both (rowsShape [4,2,1]) (four 4 1 1 1) :=
  four_double (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom3221_2222 : SomeSign (rowsShape [3,2,2,1]) (four 2 2 2 2) :=
  four_single (n:=8) [3,2,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom3221_3311 : Both (rowsShape [3,2,2,1]) (four 3 3 1 1) :=
  four_double (n:=8) [3,2,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom3311_3221 : Both (rowsShape [3,3,1,1]) (four 3 2 2 1) :=
  four_double (n:=8) [3,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom3311_3311 : Both (rowsShape [3,3,1,1]) (four 3 3 1 1) :=
  four_double (n:=8) [3,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom431_3221 : Both (rowsShape [4,3,1]) (four 3 2 2 1) :=
  four_double (n:=8) [4,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom531_3222 : Both (rowsShape [5,3,1]) (four 3 2 2 2) :=
  four_double (n:=9) [5,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom4321_3322 : SomeSign (rowsShape [4,3,2,1]) (four 3 3 2 2) :=
  four_single (n:=10) [4,3,2,1] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom433_3322 : Both (rowsShape [4,3,3]) (four 3 3 2 2) :=
  four_double (n:=10) [4,3,3] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom541_3322 : Both (rowsShape [5,4,1]) (four 3 3 2 2) :=
  four_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom541_3331 : Both (rowsShape [5,4,1]) (four 3 3 3 1) :=
  four_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom541_4222 : Both (rowsShape [5,4,1]) (four 4 2 2 2) :=
  four_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom541_4411 : Both (rowsShape [5,4,1]) (four 4 4 1 1) :=
  four_double (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom4431_3333 : Both (rowsShape [4,4,3,1]) (four 3 3 3 3) :=
  four_double (n:=12) [4,4,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom53211_3333 : Both (rowsShape [5,3,2,1,1]) (four 3 3 3 3) :=
  four_double (n:=12) [5,3,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom642_5511 : Both (rowsShape [6,4,2]) (four 5 5 1 1) :=
  four_double (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms atom642_5511
end
end KiwiLean.S0047.FiniteCore
