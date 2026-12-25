import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs08:List (List ℕ):=[[4,4,3,1],[4,4,4],[5,1,1,1,1,1,1,1],[5,2,1,1,1,1,1]]
theorem coeff08_0_false : (rs08.map (term [4,4,4] false)).sum=(-211958208:ℤ):=by decide
theorem coeff08_0_true : (rs08.map (term [4,4,4] true)).sum=(519117984:ℤ):=by decide
theorem coeff08_1_false : (rs08.map (term [3,3,3,3] false)).sum=(413138880:ℤ):=by decide
theorem coeff08_1_true : (rs08.map (term [3,3,3,3] true)).sum=(-332307360:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
