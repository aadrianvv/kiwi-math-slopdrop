import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows25:List (List ℕ):=[[10,1,1]]
theorem energy25_false : (rows25.map (finiteEnergyTerm 12 prefixX12 false)).sum=(0:ℤ):=by decide
theorem energy25_true : (rows25.map (finiteEnergyTerm 12 prefixX12 true)).sum=(0:ℤ):=by decide
theorem source25 : rows25.all sourceCheck=true:=by decide
theorem target25 : rows25.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
