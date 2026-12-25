import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs14:List (List ℕ):=[[6,5,1],[6,6],[7,1,1,1,1,1],[7,2,1,1,1]]
theorem coeff14_0_false : (rs14.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff14_0_true : (rs14.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff14_1_false : (rs14.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff14_1_true : (rs14.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
