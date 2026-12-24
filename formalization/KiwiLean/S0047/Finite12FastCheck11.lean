import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows11:List (List ℕ):=[[4,3,2,2,1],[4,3,3,1,1],[4,3,3,2],[4,4,1,1,1,1],[4,4,2,1,1]]
theorem energy11_false : (rows11.map (finiteEnergyTerm 12 prefixX12 false)).sum=(1659873600:ℤ):=by decide
theorem energy11_true : (rows11.map (finiteEnergyTerm 12 prefixX12 true)).sum=(1074427200:ℤ):=by decide
theorem source11 : rows11.all sourceCheck=true:=by decide
theorem target11 : rows11.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
