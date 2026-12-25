import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows35:List (List ℕ):=[[10,2,1,1]]
theorem energy35_false : (rows35.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy35_true : (rows35.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source35 : rows35.all sourceCheck=true:=by decide
theorem target35 : rows35.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
