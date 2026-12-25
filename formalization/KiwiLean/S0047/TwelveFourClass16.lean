import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs16:List (List ℕ):=[[7,5],[8,1,1,1,1],[8,2,1,1],[8,2,2]]
theorem coeff16_0_false : (rs16.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff16_0_true : (rs16.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff16_1_false : (rs16.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff16_1_true : (rs16.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
