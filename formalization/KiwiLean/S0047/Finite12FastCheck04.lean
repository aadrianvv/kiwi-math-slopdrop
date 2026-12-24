import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows04:List (List ℕ):=[[2,2,2,2,2,1,1]]
theorem energy04_false : (rows04.map (finiteEnergyTerm 12 prefixX12 false)).sum=(3697917300000:ℤ):=by decide
theorem energy04_true : (rows04.map (finiteEnergyTerm 12 prefixX12 true)).sum=(3697917300000:ℤ):=by decide
theorem source04 : rows04.all sourceCheck=true:=by decide
theorem target04 : rows04.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
