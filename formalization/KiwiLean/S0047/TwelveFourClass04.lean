import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs04:List (List ℕ):=[[3,3,3,1,1,1],[3,3,3,2,1],[3,3,3,3],[4,1,1,1,1,1,1,1,1]]
theorem coeff04_0_false : (rs04.map (term [4,4,4] false)).sum=(-160166160:ℤ):=by decide
theorem coeff04_0_true : (rs04.map (term [4,4,4] true)).sum=(-169895880:ℤ):=by decide
theorem coeff04_1_false : (rs04.map (term [3,3,3,3] false)).sum=(160166160:ℤ):=by decide
theorem coeff04_1_true : (rs04.map (term [3,3,3,3] true)).sum=(169895880:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
