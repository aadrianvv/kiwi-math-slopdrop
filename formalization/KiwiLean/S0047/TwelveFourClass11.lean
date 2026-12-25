import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs11:List (List ℕ):=[[5,4,3],[5,5,1,1],[5,5,2],[6,1,1,1,1,1,1]]
theorem coeff11_0_false : (rs11.map (term [4,4,4] false)).sum=(114960384:ℤ):=by decide
theorem coeff11_0_true : (rs11.map (term [4,4,4] true)).sum=(38320128:ℤ):=by decide
theorem coeff11_1_false : (rs11.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff11_1_true : (rs11.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
