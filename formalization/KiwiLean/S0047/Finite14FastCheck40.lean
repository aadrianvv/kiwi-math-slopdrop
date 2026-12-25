import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows40:List (List ℕ):=[[11,3]]
theorem energy40_false : (rows40.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy40_true : (rows40.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source40 : rows40.all sourceCheck=true:=by decide
theorem target40 : rows40.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
