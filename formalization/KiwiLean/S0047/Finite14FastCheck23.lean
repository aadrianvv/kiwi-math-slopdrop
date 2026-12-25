import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows23:List (List ℕ):=[[6,3,2,1,1,1],[6,3,2,2,1],[6,3,3,1,1],[6,3,3,2],[6,4,1,1,1,1],[6,4,2,1,1],[6,4,2,2],[6,4,3,1]]
theorem energy23_false : (rows23.map (finiteEnergyTerm 14 prefixX14 false)).sum=(188886297600:ℤ):=by decide
theorem energy23_true : (rows23.map (finiteEnergyTerm 14 prefixX14 true)).sum=(188886297600:ℤ):=by decide
theorem source23 : rows23.all sourceCheck=true:=by decide
theorem target23 : rows23.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
