import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows25:List (List ℕ):=[[7,1,1,1,1,1,1,1],[7,2,1,1,1,1,1],[7,2,2,1,1,1],[7,2,2,2,1],[7,3,1,1,1,1],[7,3,2,1,1],[7,3,2,2]]
theorem energy25_false : (rows25.map (finiteEnergyTerm 14 prefixX14 false)).sum=(3111731251200:ℤ):=by decide
theorem energy25_true : (rows25.map (finiteEnergyTerm 14 prefixX14 true)).sum=(2521053849600:ℤ):=by decide
theorem source25 : rows25.all sourceCheck=true:=by decide
theorem target25 : rows25.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
