import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows11:List (List ℕ):=[[3,2,2,2,2,2,1],[3,3,1,1,1,1,1,1,1,1],[3,3,2,1,1,1,1,1,1]]
theorem energy11_false : (rows11.map (finiteEnergyTerm 14 prefixX14 false)).sum=(35530481226240:ℤ):=by decide
theorem energy11_true : (rows11.map (finiteEnergyTerm 14 prefixX14 true)).sum=(35815263644160:ℤ):=by decide
theorem source11 : rows11.all sourceCheck=true:=by decide
theorem target11 : rows11.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
