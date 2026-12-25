import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs02:List (List ℕ):=[[3,2,1,1,1,1,1,1,1],[3,2,2,1,1,1,1,1],[3,2,2,2,1,1,1],[3,2,2,2,2,1]]
theorem coeff02_0_false : (rs02.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff02_0_true : (rs02.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff02_1_false : (rs02.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff02_1_true : (rs02.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
