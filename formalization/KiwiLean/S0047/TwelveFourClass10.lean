import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs10:List (List ℕ):=[[5,3,2,2],[5,3,3,1],[5,4,1,1,1],[5,4,2,1]]
theorem coeff10_0_false : (rs10.map (term [4,4,4] false)).sum=(0:ℤ):=by decide
theorem coeff10_0_true : (rs10.map (term [4,4,4] true)).sum=(47900160:ℤ):=by decide
theorem coeff10_1_false : (rs10.map (term [3,3,3,3] false)).sum=(-95800320:ℤ):=by decide
theorem coeff10_1_true : (rs10.map (term [3,3,3,3] true)).sum=(0:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
