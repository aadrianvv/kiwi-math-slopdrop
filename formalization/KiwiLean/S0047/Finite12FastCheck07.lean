import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows07:List (List ℕ):=[[3,2,1,1,1,1,1,1,1],[3,2,2,1,1,1,1,1],[3,2,2,2,1,1,1],[3,2,2,2,2,1],[3,3,1,1,1,1,1,1]]
theorem energy07_false : (rows07.map (finiteEnergyTerm 12 prefixX12 false)).sum=(12719968800:ℤ):=by decide
theorem energy07_true : (rows07.map (finiteEnergyTerm 12 prefixX12 true)).sum=(3723904800:ℤ):=by decide
theorem source07 : rows07.all sourceCheck=true:=by decide
theorem target07 : rows07.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
