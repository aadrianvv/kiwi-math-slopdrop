import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs05:List (List ℕ):=[[4,2,1,1,1,1,1,1],[4,2,2,1,1,1,1],[4,2,2,2,1,1],[4,2,2,2,2]]
theorem coeff05_0_false : (rs05.map (term [4,4,4] false)).sum=(-408648240:ℤ):=by decide
theorem coeff05_0_true : (rs05.map (term [4,4,4] true)).sum=(496215720:ℤ):=by decide
theorem coeff05_1_false : (rs05.map (term [3,3,3,3] false)).sum=(-94303440:ℤ):=by decide
theorem coeff05_1_true : (rs05.map (term [3,3,3,3] true)).sum=(-65114280:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
