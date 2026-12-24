import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows15:List (List ℕ):=[[5,5,1,1],[5,5,2],[6,1,1,1,1,1,1],[6,2,1,1,1,1],[6,2,2,1,1]]
theorem energy15_false : (rows15.map (finiteEnergyTerm 12 prefixX12 false)).sum=(4029379200:ℤ):=by decide
theorem energy15_true : (rows15.map (finiteEnergyTerm 12 prefixX12 true)).sum=(1634371200:ℤ):=by decide
theorem source15 : rows15.all sourceCheck=true:=by decide
theorem target15 : rows15.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
