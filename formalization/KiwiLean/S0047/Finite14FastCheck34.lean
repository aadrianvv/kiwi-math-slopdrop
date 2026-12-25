import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows34:List (List ℕ):=[[10,1,1,1,1]]
theorem energy34_false : (rows34.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy34_true : (rows34.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source34 : rows34.all sourceCheck=true:=by decide
theorem target34 : rows34.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
