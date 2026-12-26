import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom652_4333 : Both (rowsShape [6,5,2]) (four 4 3 3 3) :=
  four_double (n:=13) [6,5,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom652_4441 : Both (rowsShape [6,5,2]) (four 4 4 4 1) :=
  four_double (n:=13) [6,5,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom751_4333 : Both (rowsShape [7,5,1]) (four 4 3 3 3) :=
  four_double (n:=13) [7,5,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom751_4432 : Both (rowsShape [7,5,1]) (four 4 4 3 2) :=
  four_double (n:=13) [7,5,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom751_4441 : Both (rowsShape [7,5,1]) (four 4 4 4 1) :=
  four_double (n:=13) [7,5,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom7331_4433 : Both (rowsShape [7,3,3,1]) (four 4 4 3 3) :=
  four_double (n:=14) [7,3,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom7331_4442 : Both (rowsShape [7,3,3,1]) (four 4 4 4 2) :=
  four_double (n:=14) [7,3,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms atom7331_4442
end
end KiwiLean.S0047.FiniteCore
