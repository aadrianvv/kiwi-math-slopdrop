import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows12:List (List ℕ):=[[3,3,2,2,1,1,1,1],[3,3,2,2,2,1,1],[3,3,2,2,2,2],[3,3,3,1,1,1,1,1],[3,3,3,2,1,1,1],[3,3,3,2,2,1],[3,3,3,3,1,1]]
theorem energy12_false : (rows12.map (finiteEnergyTerm 14 prefixX14 false)).sum=(686354148480:ℤ):=by decide
theorem energy12_true : (rows12.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1349554926720:ℤ):=by decide
theorem source12 : rows12.all sourceCheck=true:=by decide
theorem target12 : rows12.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
