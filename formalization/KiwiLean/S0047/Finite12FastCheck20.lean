import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows20:List (List ℕ):=[[8,2,1,1],[8,2,2],[8,3,1]]
theorem energy20_false : (rows20.map (finiteEnergyTerm 12 prefixX12 false)).sum=(439084800:ℤ):=by decide
theorem energy20_true : (rows20.map (finiteEnergyTerm 12 prefixX12 true)).sum=(439084800:ℤ):=by decide
theorem source20 : rows20.all sourceCheck=true:=by decide
theorem target20 : rows20.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
