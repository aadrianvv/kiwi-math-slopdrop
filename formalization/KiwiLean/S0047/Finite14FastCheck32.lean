import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows32:List (List ℕ):=[[9,3,1,1],[9,3,2],[9,4,1]]
theorem energy32_false : (rows32.map (finiteEnergyTerm 14 prefixX14 false)).sum=(9686476800:ℤ):=by decide
theorem energy32_true : (rows32.map (finiteEnergyTerm 14 prefixX14 true)).sum=(9686476800:ℤ):=by decide
theorem source32 : rows32.all sourceCheck=true:=by decide
theorem target32 : rows32.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
