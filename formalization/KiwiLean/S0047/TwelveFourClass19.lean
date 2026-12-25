import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs19:List (List ℕ):=[[12]]
theorem coeff19_0_false : (rs19.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff19_0_true : (rs19.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff19_1_false : (rs19.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff19_1_true : (rs19.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
