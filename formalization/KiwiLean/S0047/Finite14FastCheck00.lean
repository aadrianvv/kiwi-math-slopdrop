import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows00:List (List ℕ):=[[1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem energy00_false : (rows00.map (finiteEnergyTerm 14 prefixX14 false)).sum=(22197110550250521600:ℤ):=by decide
theorem energy00_true : (rows00.map (finiteEnergyTerm 14 prefixX14 true)).sum=(22198404125852697600:ℤ):=by decide
theorem source00 : rows00.all sourceCheck=true:=by decide
theorem target00 : rows00.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
