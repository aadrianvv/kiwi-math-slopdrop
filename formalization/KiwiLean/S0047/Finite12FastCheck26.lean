import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows26:List (List ℕ):=[[10,2],[11,1],[12]]
theorem energy26_false : (rows26.map (finiteEnergyTerm 12 prefixX12 false)).sum=(159667200:ℤ):=by decide
theorem energy26_true : (rows26.map (finiteEnergyTerm 12 prefixX12 true)).sum=(159667200:ℤ):=by decide
theorem source26 : rows26.all sourceCheck=true:=by decide
theorem target26 : rows26.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
