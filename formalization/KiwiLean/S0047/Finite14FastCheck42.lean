import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows42:List (List ℕ):=[[12,2],[13,1],[14]]
theorem energy42_false : (rows42.map (finiteEnergyTerm 14 prefixX14 false)).sum=(24908083200:ℤ):=by decide
theorem energy42_true : (rows42.map (finiteEnergyTerm 14 prefixX14 true)).sum=(24908083200:ℤ):=by decide
theorem source42 : rows42.all sourceCheck=true:=by decide
theorem target42 : rows42.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
