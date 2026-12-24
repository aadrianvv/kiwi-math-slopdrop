import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows16:List (List ℕ):=[[6,2,2,2],[6,3,1,1,1],[6,3,2,1],[6,3,3],[6,4,1,1]]
theorem energy16_false : (rows16.map (finiteEnergyTerm 12 prefixX12 false)).sum=(986832000:ℤ):=by decide
theorem energy16_true : (rows16.map (finiteEnergyTerm 12 prefixX12 true)).sum=(401385600:ℤ):=by decide
theorem source16 : rows16.all sourceCheck=true:=by decide
theorem target16 : rows16.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
