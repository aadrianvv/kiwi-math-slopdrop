import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows28:List (List ℕ):=[[8,1,1,1,1,1,1],[8,2,1,1,1,1],[8,2,2,1,1],[8,2,2,2],[8,3,1,1,1],[8,3,2,1]]
theorem energy28_false : (rows28.map (finiteEnergyTerm 14 prefixX14 false)).sum=(1216621486080:ℤ):=by decide
theorem energy28_true : (rows28.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1216621486080:ℤ):=by decide
theorem source28 : rows28.all sourceCheck=true:=by decide
theorem target28 : rows28.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
