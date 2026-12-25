import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs07:List (List ℕ):=[[4,3,3,2],[4,4,1,1,1,1],[4,4,2,1,1],[4,4,2,2]]
theorem coeff07_0_false : (rs07.map (term [4,4,4] false)).sum=(-29937600:ℤ):=by decide
theorem coeff07_0_true : (rs07.map (term [4,4,4] true)).sum=(-74844000:ℤ):=by decide
theorem coeff07_1_false : (rs07.map (term [3,3,3,3] false)).sum=(-29937600:ℤ):=by decide
theorem coeff07_1_true : (rs07.map (term [3,3,3,3] true)).sum=(194594400:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
