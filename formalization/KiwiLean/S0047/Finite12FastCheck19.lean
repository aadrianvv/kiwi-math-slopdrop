import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows19:List (List ℕ):=[[7,4,1],[7,5],[8,1,1,1,1]]
theorem energy19_false : (rows19.map (finiteEnergyTerm 12 prefixX12 false)).sum=(39916800:ℤ):=by decide
theorem energy19_true : (rows19.map (finiteEnergyTerm 12 prefixX12 true)).sum=(39916800:ℤ):=by decide
theorem source19 : rows19.all sourceCheck=true:=by decide
theorem target19 : rows19.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
