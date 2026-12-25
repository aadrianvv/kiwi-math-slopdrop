import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows38:List (List ℕ):=[[11,1,1,1]]
theorem energy38_false : (rows38.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy38_true : (rows38.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source38 : rows38.all sourceCheck=true:=by decide
theorem target38 : rows38.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
