import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows19:List (List ℕ):=[[5,2,2,1,1,1,1,1],[5,2,2,2,1,1,1],[5,2,2,2,2,1],[5,3,1,1,1,1,1,1],[5,3,2,1,1,1,1],[5,3,2,2,1,1],[5,3,2,2,2],[5,3,3,1,1,1]]
theorem energy19_false : (rows19.map (finiteEnergyTerm 14 prefixX14 false)).sum=(491407076160:ℤ):=by decide
theorem energy19_true : (rows19.map (finiteEnergyTerm 14 prefixX14 true)).sum=(1589369221440:ℤ):=by decide
theorem source19 : rows19.all sourceCheck=true:=by decide
theorem target19 : rows19.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
