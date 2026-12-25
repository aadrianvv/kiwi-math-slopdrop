import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows18:List (List ℕ):=[[4,4,4,2],[5,1,1,1,1,1,1,1,1,1],[5,2,1,1,1,1,1,1,1]]
theorem energy18_false : (rows18.map (finiteEnergyTerm 14 prefixX14 false)).sum=(1129382654400:ℤ):=by decide
theorem energy18_true : (rows18.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1195304510400:ℤ):=by decide
theorem source18 : rows18.all sourceCheck=true:=by decide
theorem target18 : rows18.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
