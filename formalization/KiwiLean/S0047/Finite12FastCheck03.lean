import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows03:List (List ℕ):=[[2,2,2,1,1,1,1,1,1],[2,2,2,2,1,1,1,1]]
theorem energy03_false : (rows03.map (finiteEnergyTerm 12 prefixX12 false)).sum=(3789175143600:ℤ):=by decide
theorem energy03_true : (rows03.map (finiteEnergyTerm 12 prefixX12 true)).sum=(4019694663600:ℤ):=by decide
theorem source03 : rows03.all sourceCheck=true:=by decide
theorem target03 : rows03.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
