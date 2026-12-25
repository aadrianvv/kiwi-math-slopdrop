import KiwiLean.S0047.TwelveFourClassCore
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
def rs00:List (List ℕ):=[[1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1]]
theorem coeff00_0_false : (rs00.map (term [4,4,4] false)).sum=(4358615184:ℤ):=by decide
theorem coeff00_0_true : (rs00.map (term [4,4,4] true)).sum=(4635238608:ℤ):=by decide
theorem coeff00_1_false : (rs00.map (term [3,3,3,3] false)).sum=(2698874640:ℤ):=by decide
theorem coeff00_1_true : (rs00.map (term [3,3,3,3] true)).sum=(2649477600:ℤ):=by decide
end
end KiwiLean.S0047.TwelveFour
