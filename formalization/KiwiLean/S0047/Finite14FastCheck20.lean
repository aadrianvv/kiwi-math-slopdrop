import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows20:List (List ℕ):=[[5,3,3,2,1],[5,3,3,3],[5,4,1,1,1,1,1],[5,4,2,1,1,1],[5,4,2,2,1],[5,4,3,1,1],[5,4,3,2],[5,4,4,1]]
theorem energy20_false : (rows20.map (finiteEnergyTerm 14 prefixX14 false)).sum=(148929580800:ℤ):=by decide
theorem energy20_true : (rows20.map (finiteEnergyTerm 14 prefixX14 true)).sum=(162921158400:ℤ):=by decide
theorem source20 : rows20.all sourceCheck=true:=by decide
theorem target20 : rows20.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
