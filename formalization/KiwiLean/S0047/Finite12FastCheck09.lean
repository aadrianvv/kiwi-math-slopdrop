import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows09:List (List ℕ):=[[3,3,3,3],[4,1,1,1,1,1,1,1,1],[4,2,1,1,1,1,1,1]]
theorem energy09_false : (rows09.map (finiteEnergyTerm 12 prefixX12 false)).sum=(24308653600:ℤ):=by decide
theorem energy09_true : (rows09.map (finiteEnergyTerm 12 prefixX12 true)).sum=(5688698400:ℤ):=by decide
theorem source09 : rows09.all sourceCheck=true:=by decide
theorem target09 : rows09.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
