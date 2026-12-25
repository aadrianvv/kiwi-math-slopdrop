import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows17:List (List ℕ):=[[4,4,1,1,1,1,1,1],[4,4,2,1,1,1,1],[4,4,2,2,1,1],[4,4,2,2,2],[4,4,3,1,1,1],[4,4,3,2,1],[4,4,3,3],[4,4,4,1,1]]
theorem energy17_false : (rows17.map (finiteEnergyTerm 14 prefixX14 false)).sum=(6176581931520:ℤ):=by decide
theorem energy17_true : (rows17.map (finiteEnergyTerm 14 prefixX14 true)).sum=(7431949324800:ℤ):=by decide
theorem source17 : rows17.all sourceCheck=true:=by decide
theorem target17 : rows17.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
