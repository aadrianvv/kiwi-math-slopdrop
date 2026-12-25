import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows36:List (List ℕ):=[[10,2,2],[10,3,1]]
theorem energy36_false : (rows36.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy36_true : (rows36.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source36 : rows36.all sourceCheck=true:=by decide
theorem target36 : rows36.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
