import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows30:List (List ℕ):=[[8,6]]
theorem energy30_false : (rows30.map (finiteEnergyTerm 14 prefixX14 false)).sum=(29059430400:ℤ):=by decide
theorem energy30_true : (rows30.map (finiteEnergyTerm 14 prefixX14 true)).sum=(29059430400:ℤ):=by decide
theorem source30 : rows30.all sourceCheck=true:=by decide
theorem target30 : rows30.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
