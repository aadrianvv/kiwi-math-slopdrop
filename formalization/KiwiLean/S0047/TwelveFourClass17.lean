import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs17:List (List ℕ):=[[8,3,1],[8,4],[9,1,1,1],[9,2,1]]
theorem coeff17_0_false : (rs17.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff17_0_true : (rs17.map (term [4,4,4] true)).sum=(0:ℤ):=by decide
theorem coeff17_1_false : (rs17.map (term [3,3,3,3] false)).sum=(0:ℤ):=by decide
theorem coeff17_1_true : (rs17.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
