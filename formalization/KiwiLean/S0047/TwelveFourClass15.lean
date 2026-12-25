import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs15:List (List ℕ):=[[7,2,2,1],[7,3,1,1],[7,3,2],[7,4,1]]
theorem coeff15_0_false : (rs15.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff15_0_true : (rs15.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff15_1_false : (rs15.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff15_1_true : (rs15.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
