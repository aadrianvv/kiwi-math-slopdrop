import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows04:List (List ℕ):=[[2,2,2,2,1,1,1,1,1,1]]
theorem energy04_false : (rows04.map (finiteEnergyTerm 14 prefixX14 false)).sum=(1113444041149440:ℤ):=by decide
theorem energy04_true : (rows04.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1911299762211840:ℤ):=by decide
theorem source04 : rows04.all sourceCheck=true:=by decide
theorem target04 : rows04.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
