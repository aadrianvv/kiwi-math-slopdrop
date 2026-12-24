import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows21:List (List ℕ):=[[8,4]]
theorem energy21_false : (rows21.map (finiteEnergyTerm 12 prefixX12 false)).sum=(239500800:ℤ):=by decide
theorem energy21_true : (rows21.map (finiteEnergyTerm 12 prefixX12 true)).sum=(239500800:ℤ):=by decide
theorem source21 : rows21.all sourceCheck=true:=by decide
theorem target21 : rows21.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
