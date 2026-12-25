import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs13:List (List ℕ):=[[6,3,2,1],[6,3,3],[6,4,1,1],[6,4,2]]
theorem coeff13_0_false : (rs13.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff13_0_true : (rs13.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff13_1_false : (rs13.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff13_1_true : (rs13.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
