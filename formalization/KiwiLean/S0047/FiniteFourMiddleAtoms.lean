import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom4421_3332 : Both (rowsShape [4,4,2,1]) (four 3 3 3 2) :=
  four_double (n:=11) [4,4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom6311_3332 : Both (rowsShape [6,3,1,1]) (four 3 3 3 2) :=
  four_double (n:=11) [6,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom641_4331 : Both (rowsShape [6,4,1]) (four 4 3 3 1) :=
  four_double (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom731_4331 : Both (rowsShape [7,3,1]) (four 4 3 3 1) :=
  four_double (n:=11) [7,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom6321_3333 : Both (rowsShape [6,3,2,1]) (four 3 3 3 3) :=
  four_double (n:=12) [6,3,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom651_4431 : Both (rowsShape [6,5,1]) (four 4 4 3 1) :=
  four_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom651_5511 : Both (rowsShape [6,5,1]) (four 5 5 1 1) :=
  four_double (n:=12) [6,5,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom7311_4332 : Both (rowsShape [7,3,1,1]) (four 4 3 3 2) :=
  four_double (n:=12) [7,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms atom7311_4332
end
end KiwiLean.S0047.FiniteCore
