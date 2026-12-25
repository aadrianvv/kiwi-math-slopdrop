import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows16:List (List ℕ):=[[4,3,1,1,1,1,1,1,1],[4,3,2,1,1,1,1,1],[4,3,2,2,1,1,1],[4,3,2,2,2,1],[4,3,3,1,1,1,1],[4,3,3,2,1,1],[4,3,3,2,2],[4,3,3,3,1]]
theorem energy16_false : (rows16.map (finiteEnergyTerm 14 prefixX14 false)).sum=(1982760299520:ℤ):=by decide
theorem energy16_true : (rows16.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1533307776000:ℤ):=by decide
theorem source16 : rows16.all sourceCheck=true:=by decide
theorem target16 : rows16.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
