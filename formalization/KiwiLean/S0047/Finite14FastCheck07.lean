import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows07:List (List ℕ):=[[2,2,2,2,2,2,2]]
theorem energy07_false : (rows07.map (finiteEnergyTerm 14 prefixX14 false)).sum=(636681741696000:ℤ):=by decide
theorem energy07_true : (rows07.map (finiteEnergyTerm 14 prefixX14 true)).sum=(636681741696000:ℤ):=by decide
theorem source07 : rows07.all sourceCheck=true:=by decide
theorem target07 : rows07.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
