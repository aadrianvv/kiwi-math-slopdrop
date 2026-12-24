import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows00:List (List ℕ):=[[1,1,1,1,1,1,1,1,1,1,1,1]]
theorem energy00_false : (rows00.map (finiteEnergyTerm 12 prefixX12 false)).sum=(3514391093290000:ℤ):=by decide
theorem energy00_true : (rows00.map (finiteEnergyTerm 12 prefixX12 true)).sum=(3516217225290000:ℤ):=by decide
theorem source00 : rows00.all sourceCheck=true:=by decide
theorem target00 : rows00.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
