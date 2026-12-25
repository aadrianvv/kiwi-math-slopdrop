import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows24:List (List ℕ):=[[6,4,4],[6,5,1,1,1],[6,5,2,1],[6,5,3],[6,6,1,1],[6,6,2]]
theorem energy24_false : (rows24.map (finiteEnergyTerm 14 prefixX14 false)).sum=(100255034880:ℤ):=by decide
theorem energy24_true : (rows24.map (finiteEnergyTerm 14 prefixX14 true)).sum=(100255034880:ℤ):=by decide
theorem source24 : rows24.all sourceCheck=true:=by decide
theorem target24 : rows24.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
