import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs09:List (List ℕ):=[[5,2,2,1,1,1],[5,2,2,2,1],[5,3,1,1,1,1],[5,3,2,1,1]]
theorem coeff09_0_false : (rs09.map (term [4,4,4] false)).sum=(-287400960:ℤ):=by decide
theorem coeff09_0_true : (rs09.map (term [4,4,4] true)).sum=(143700480:ℤ):=by decide
theorem coeff09_1_false : (rs09.map (term [3,3,3,3] false)).sum=(143700480:ℤ):=by decide
theorem coeff09_1_true : (rs09.map (term [3,3,3,3] true)).sum=(-71850240:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
