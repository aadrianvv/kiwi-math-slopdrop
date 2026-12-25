import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows13:List (List ℕ):=[[3,3,3,3,2]]
theorem energy13_false : (rows13.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy13_true : (rows13.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source13 : rows13.all sourceCheck=true:=by decide
theorem target13 : rows13.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
