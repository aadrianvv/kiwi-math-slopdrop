import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows02:List (List ℕ):=[[2,2,1,1,1,1,1,1,1,1]]
theorem energy02_false : (rows02.map (finiteEnergyTerm 12 prefixX12 false)).sum=(210290850000:ℤ):=by decide
theorem energy02_true : (rows02.map (finiteEnergyTerm 12 prefixX12 true)).sum=(1106755650000:ℤ):=by decide
theorem source02 : rows02.all sourceCheck=true:=by decide
theorem target02 : rows02.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
