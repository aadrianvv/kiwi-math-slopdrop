import KiwiLean.S0047.Finite12FastData
namespace KiwiLean.S0047.Twelve
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows17:List (List ℕ):=[[6,4,2],[6,5,1],[6,6]]
theorem energy17_false : (rows17.map (finiteEnergyTerm 12 prefixX12 false)).sum=(66528000:ℤ):=by decide
theorem energy17_true : (rows17.map (finiteEnergyTerm 12 prefixX12 true)).sum=(279417600:ℤ):=by decide
theorem source17 : rows17.all sourceCheck=true:=by decide
theorem target17 : rows17.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Twelve
