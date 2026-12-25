import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows15:List (List ℕ):=[[4,2,1,1,1,1,1,1,1,1],[4,2,2,1,1,1,1,1,1],[4,2,2,2,1,1,1,1],[4,2,2,2,2,1,1],[4,2,2,2,2,2]]
theorem energy15_false : (rows15.map (finiteEnergyTerm 14 prefixX14 false)).sum=(81223598776320:ℤ):=by decide
theorem energy15_true : (rows15.map (finiteEnergyTerm 14 prefixX14 true)).sum=(75555626065920:ℤ):=by decide
theorem source15 : rows15.all sourceCheck=true:=by decide
theorem target15 : rows15.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
