import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows18:List (List ℕ):=[[7,1,1,1,1,1],[7,2,1,1,1],[7,2,2,1],[7,3,1,1],[7,3,2]]
theorem energy18_false : (rows18.map (finiteEnergyTerm 12 prefixX12 false)).sum=(0:ℤ):=by decide
theorem energy18_true : (rows18.map (finiteEnergyTerm 12 prefixX12 true)).sum=(0:ℤ):=by decide
theorem source18 : rows18.all sourceCheck=true:=by decide
theorem target18 : rows18.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
