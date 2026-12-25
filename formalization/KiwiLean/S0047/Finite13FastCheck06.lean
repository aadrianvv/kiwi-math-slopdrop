import KiwiLean.S0047.Finite13FastData
namespace KiwiLean.S0047.Thirteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows06:List (List ℕ):=[[2,2,2,2,2,2,1]]
theorem energy06_false : (rows06.map (finiteEnergyTerm 13 prefixX13 false)).sum=(12495589666560:ℤ):=by decide
theorem energy06_true : (rows06.map (finiteEnergyTerm 13 prefixX13 true)).sum=(67902236962560:ℤ):=by decide
theorem source06 : rows06.all sourceCheck=true:=by decide
theorem target06 : rows06.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Thirteen
