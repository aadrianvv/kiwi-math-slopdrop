import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs01:List (List ℕ):=[[2,2,2,2,1,1,1,1],[2,2,2,2,2,1,1],[2,2,2,2,2,2],[3,1,1,1,1,1,1,1,1,1]]
theorem coeff01_0_false : (rs01.map (term [4,4,4] false)).sum=(-1459458000:ℤ):=by decide
theorem coeff01_0_true : (rs01.map (term [4,4,4] true)).sum=(2986275600:ℤ):=by decide
theorem coeff01_1_false : (rs01.map (term [3,3,3,3] false)).sum=(1594177200:ℤ):=by decide
theorem coeff01_1_true : (rs01.map (term [3,3,3,3] true)).sum=(-628689600:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
