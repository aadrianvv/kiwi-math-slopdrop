import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows29:List (List ℕ):=[[8,3,3],[8,4,1,1],[8,4,2],[8,5,1]]
theorem energy29_false : (rows29.map (finiteEnergyTerm 14 prefixX14 false)).sum=(18404305920:ℤ):=by decide
theorem energy29_true : (rows29.map (finiteEnergyTerm 14 prefixX14 true)).sum=(18404305920:ℤ):=by decide
theorem source29 : rows29.all sourceCheck=true:=by decide
theorem target29 : rows29.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
