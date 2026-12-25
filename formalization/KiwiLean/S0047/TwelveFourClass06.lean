import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs06:List (List ℕ):=[[4,3,1,1,1,1,1],[4,3,2,1,1,1],[4,3,2,2,1],[4,3,3,1,1]]
theorem coeff06_0_false : (rs06.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff06_0_true : (rs06.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff06_1_false : (rs06.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff06_1_true : (rs06.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
