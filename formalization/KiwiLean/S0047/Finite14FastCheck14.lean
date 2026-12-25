import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows14:List (List ℕ):=[[4,1,1,1,1,1,1,1,1,1,1]]
theorem energy14_false : (rows14.map (finiteEnergyTerm 14 prefixX14 false)).sum=(615014400:ℤ):=by decide
theorem energy14_true : (rows14.map (finiteEnergyTerm 14 prefixX14 true)).sum=(615014400:ℤ):=by decide
theorem source14 : rows14.all sourceCheck=true:=by decide
theorem target14 : rows14.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
