import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows12:List (List ℕ):=[[4,4,2,2],[4,4,3,1],[4,4,4],[5,1,1,1,1,1,1,1]]
theorem energy12_false : (rows12.map (finiteEnergyTerm 12 prefixX12 false)).sum=(2464862400:ℤ):=by decide
theorem energy12_true : (rows12.map (finiteEnergyTerm 12 prefixX12 true)).sum=(548856000:ℤ):=by decide
theorem source12 : rows12.all sourceCheck=true:=by decide
theorem target12 : rows12.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
