import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows27:List (List ℕ):=[[7,7]]
theorem energy27_false : (rows27.map (finiteEnergyTerm 14 prefixX14 false)).sum=(32024678400:ℤ):=by decide
theorem energy27_true : (rows27.map (finiteEnergyTerm 14 prefixX14 true)).sum=(3558297600:ℤ):=by decide
theorem source27 : rows27.all sourceCheck=true:=by decide
theorem target27 : rows27.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
