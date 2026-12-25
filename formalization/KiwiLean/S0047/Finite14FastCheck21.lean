import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows21:List (List ℕ):=[[5,5,1,1,1,1],[5,5,2,1,1],[5,5,2,2],[5,5,3,1],[5,5,4]]
theorem energy21_false : (rows21.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy21_true : (rows21.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source21 : rows21.all sourceCheck=true:=by decide
theorem target21 : rows21.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
