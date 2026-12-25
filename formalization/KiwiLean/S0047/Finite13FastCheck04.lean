import KiwiLean.S0047.Finite13FastData
namespace KiwiLean.S0047.Thirteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows04:List (List ℕ):=[[2,2,2,2,1,1,1,1,1]]
theorem energy04_false : (rows04.map (finiteEnergyTerm 13 prefixX13 false)).sum=(25407939997440:ℤ):=by decide
theorem energy04_true : (rows04.map (finiteEnergyTerm 13 prefixX13 true)).sum=(45354333024000:ℤ):=by decide
theorem source04 : rows04.all sourceCheck=true:=by decide
theorem target04 : rows04.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Thirteen
