import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows14:List (List ℕ):=[[5,3,2,2],[5,3,3,1],[5,4,1,1,1],[5,4,2,1],[5,4,3]]
theorem energy14_false : (rows14.map (finiteEnergyTerm 12 prefixX12 false)).sum=(0:ℤ):=by decide
theorem energy14_true : (rows14.map (finiteEnergyTerm 12 prefixX12 true)).sum=(0:ℤ):=by decide
theorem source14 : rows14.all sourceCheck=true:=by decide
theorem target14 : rows14.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
