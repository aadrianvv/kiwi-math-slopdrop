import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows08:List (List ℕ):=[[3,1,1,1,1,1,1,1,1,1,1,1]]
theorem energy08_false : (rows08.map (finiteEnergyTerm 14 prefixX14 false)).sum=(11200327221283200:ℤ):=by decide
theorem energy08_true : (rows08.map (finiteEnergyTerm 14 prefixX14 true)).sum=(11177723135779200:ℤ):=by decide
theorem source08 : rows08.all sourceCheck=true:=by decide
theorem target08 : rows08.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
