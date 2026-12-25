import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows09:List (List ℕ):=[[3,2,1,1,1,1,1,1,1,1,1]]
theorem energy09_false : (rows09.map (finiteEnergyTerm 14 prefixX14 false)).sum=(156972816000:ℤ):=by decide
theorem energy09_true : (rows09.map (finiteEnergyTerm 14 prefixX14 true)).sum=(156972816000:ℤ):=by decide
theorem source09 : rows09.all sourceCheck=true:=by decide
theorem target09 : rows09.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
