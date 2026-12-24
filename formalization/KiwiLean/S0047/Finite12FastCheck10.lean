import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows10:List (List ℕ):=[[4,2,2,1,1,1,1],[4,2,2,2,1,1],[4,2,2,2,2],[4,3,1,1,1,1,1],[4,3,2,1,1,1]]
theorem energy10_false : (rows10.map (finiteEnergyTerm 12 prefixX12 false)).sum=(48846520800:ℤ):=by decide
theorem energy10_true : (rows10.map (finiteEnergyTerm 12 prefixX12 true)).sum=(38202040800:ℤ):=by decide
theorem source10 : rows10.all sourceCheck=true:=by decide
theorem target10 : rows10.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
