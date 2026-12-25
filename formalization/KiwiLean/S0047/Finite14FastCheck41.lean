import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows41:List (List ℕ):=[[12,1,1]]
theorem energy41_false : (rows41.map (finiteEnergyTerm 14 prefixX14 false)).sum=(0:ℤ):=by decide
theorem energy41_true : (rows41.map (finiteEnergyTerm 14 prefixX14 true)).sum=(0:ℤ):=by decide
theorem source41 : rows41.all sourceCheck=true:=by decide
theorem target41 : rows41.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
