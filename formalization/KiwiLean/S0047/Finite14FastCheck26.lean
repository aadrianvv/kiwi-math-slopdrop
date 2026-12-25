import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows26:List (List ℕ):=[[7,3,3,1],[7,4,1,1,1],[7,4,2,1],[7,4,3],[7,5,1,1],[7,5,2],[7,6,1]]
theorem energy26_false : (rows26.map (finiteEnergyTerm 14 prefixX14 false)).sum=(12454041600:ℤ):=by decide
theorem energy26_true : (rows26.map (finiteEnergyTerm 14 prefixX14 true)).sum=(62270208000:ℤ):=by decide
theorem source26 : rows26.all sourceCheck=true:=by decide
theorem target26 : rows26.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
