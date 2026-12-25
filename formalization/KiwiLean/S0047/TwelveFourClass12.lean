import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs12:List (List ℕ):=[[6,2,1,1,1,1],[6,2,2,1,1],[6,2,2,2],[6,3,1,1,1]]
theorem coeff12_0_false : (rs12.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff12_0_true : (rs12.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff12_1_false : (rs12.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff12_1_true : (rs12.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
