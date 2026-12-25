import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows22:List (List ℕ):=[[6,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1],[6,2,2,1,1,1,1],[6,2,2,2,1,1],[6,2,2,2,2],[6,3,1,1,1,1,1]]
theorem energy22_false : (rows22.map (finiteEnergyTerm 14 prefixX14 false)).sum=(1948434808320:ℤ):=by decide
theorem energy22_true : (rows22.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1948434808320:ℤ):=by decide
theorem source22 : rows22.all sourceCheck=true:=by decide
theorem target22 : rows22.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
