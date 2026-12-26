import KiwiLean.S0047.FiniteFourAtoms

/-! Signed packet checks using the direct character evaluator. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem atom742_4441 : Both (rowsShape [7,4,2]) (four 4 4 4 1) :=
  four_double (n:=13) [7,4,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom653_4442 : Both (rowsShape [6,5,3]) (four 4 4 4 2) :=
  four_double (n:=14) [6,5,3] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem atom653_5333 : Both (rowsShape [6,5,3]) (four 5 3 3 3) :=
  four_double (n:=14) [6,5,3] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms atom653_5333
end
end KiwiLean.S0047.FiniteCore
