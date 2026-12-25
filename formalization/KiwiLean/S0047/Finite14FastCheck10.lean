import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows10:List (List ℕ):=[[3,2,2,1,1,1,1,1,1,1],[3,2,2,2,1,1,1,1,1],[3,2,2,2,2,1,1,1]]
theorem energy10_false : (rows10.map (finiteEnergyTerm 14 prefixX14 false)).sum=(108111384501120:ℤ):=by decide
theorem energy10_true : (rows10.map (finiteEnergyTerm 14 prefixX14 true)).sum=(67332700955520:ℤ):=by decide
theorem source10 : rows10.all sourceCheck=true:=by decide
theorem target10 : rows10.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
