import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows24:List (List ℕ):=[[9,3]]
theorem energy24_false : (rows24.map (finiteEnergyTerm 12 prefixX12 false)).sum=(70963200:ℤ):=by decide
theorem energy24_true : (rows24.map (finiteEnergyTerm 12 prefixX12 true)).sum=(0:ℤ):=by decide
theorem source24 : rows24.all sourceCheck=true:=by decide
theorem target24 : rows24.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
