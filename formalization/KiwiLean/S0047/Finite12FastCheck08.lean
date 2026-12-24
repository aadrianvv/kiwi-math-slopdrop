import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows08:List (List ℕ):=[[3,3,2,1,1,1,1],[3,3,2,2,1,1],[3,3,2,2,2],[3,3,3,1,1,1],[3,3,3,2,1]]
theorem energy08_false : (rows08.map (finiteEnergyTerm 12 prefixX12 false)).sum=(657641600:ℤ):=by decide
theorem energy08_true : (rows08.map (finiteEnergyTerm 12 prefixX12 true)).sum=(265372800:ℤ):=by decide
theorem source08 : rows08.all sourceCheck=true:=by decide
theorem target08 : rows08.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
