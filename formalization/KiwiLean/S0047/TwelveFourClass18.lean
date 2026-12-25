import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs18:List (List ℕ):=[[9,3],[10,1,1],[10,2],[11,1]]
theorem coeff18_0_false : (rs18.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff18_0_true : (rs18.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff18_1_false : (rs18.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff18_1_true : (rs18.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
