import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows33:List (List ℕ):=[[9,5]]
theorem energy33_false : (rows33.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy33_true : (rows33.map (finiteEnergyTerm 14 prefixX14 true)).sum=(7749181440:ℤ):=by decide
theorem source33 : rows33.all sourceCheck=true:=by decide
theorem target33 : rows33.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
