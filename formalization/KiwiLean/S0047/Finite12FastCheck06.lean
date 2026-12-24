import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows06:List (List ℕ):=[[3,1,1,1,1,1,1,1,1,1]]
theorem energy06_false : (rows06.map (finiteEnergyTerm 12 prefixX12 false)).sum=(10868396000:ℤ):=by decide
theorem energy06_true : (rows06.map (finiteEnergyTerm 12 prefixX12 true)).sum=(10264716000:ℤ):=by decide
theorem source06 : rows06.all sourceCheck=true:=by decide
theorem target06 : rows06.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
