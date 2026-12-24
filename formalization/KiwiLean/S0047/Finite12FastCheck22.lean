import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows22:List (List ℕ):=[[9,1,1,1]]
theorem energy22_false : (rows22.map (finiteEnergyTerm 12 prefixX12 false)).sum=(35481600:ℤ):=by decide
theorem energy22_true : (rows22.map (finiteEnergyTerm 12 prefixX12 true)).sum=(319334400:ℤ):=by decide
theorem source22 : rows22.all sourceCheck=true:=by decide
theorem target22 : rows22.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
