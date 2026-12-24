import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows23:List (List ℕ):=[[9,2,1]]
theorem energy23_false : (rows23.map (finiteEnergyTerm 12 prefixX12 false)).sum=(106444800:ℤ):=by decide
theorem energy23_true : (rows23.map (finiteEnergyTerm 12 prefixX12 true)).sum=(106444800:ℤ):=by decide
theorem source23 : rows23.all sourceCheck=true:=by decide
theorem target23 : rows23.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
