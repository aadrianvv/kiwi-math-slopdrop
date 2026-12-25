import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows37:List (List ℕ):=[[10,4]]
theorem energy37_false : (rows37.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy37_true : (rows37.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source37 : rows37.all sourceCheck=true:=by decide
theorem target37 : rows37.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
