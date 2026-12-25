import KiwiLean.S0047.Finite14FastData
namespace KiwiLean.S0047.Fourteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows31:List (List ℕ):=[[9,1,1,1,1,1],[9,2,1,1,1],[9,2,2,1]]
theorem energy31_false : (rows31.map (finiteEnergyTerm 14 prefixX14 false)).sum=(106551244800:ℤ):=by decide
theorem energy31_true : (rows31.map (finiteEnergyTerm 14 prefixX14 true)).sum=(292531599360:ℤ):=by decide
theorem source31 : rows31.all sourceCheck=true:=by decide
theorem target31 : rows31.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Fourteen
