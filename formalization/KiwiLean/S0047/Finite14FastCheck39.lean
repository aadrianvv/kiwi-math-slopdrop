import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows39:List (List ℕ):=[[11,2,1]]
theorem energy39_false : (rows39.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy39_true : (rows39.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source39 : rows39.all sourceCheck=true:=by decide
theorem target39 : rows39.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
