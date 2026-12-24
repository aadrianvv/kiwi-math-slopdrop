import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows05:List (List ℕ):=[[2,2,2,2,2,2]]
theorem energy05_false : (rows05.map (finiteEnergyTerm 12 prefixX12 false)).sum=(553949550000:ℤ):=by decide
theorem energy05_true : (rows05.map (finiteEnergyTerm 12 prefixX12 true)).sum=(682015950000:ℤ):=by decide
theorem source05 : rows05.all sourceCheck=true:=by decide
theorem target05 : rows05.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
