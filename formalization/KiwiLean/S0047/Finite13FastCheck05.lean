import KiwiLean.S0047.Finite13FastData
namespace KiwiLean.S0047.Thirteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows05:List (List ℕ):=[[2,2,2,2,2,1,1,1]]
theorem energy05_false : (rows05.map (finiteEnergyTerm 13 prefixX13 false)).sum=(69327567429120:ℤ):=by decide
theorem energy05_true : (rows05.map (finiteEnergyTerm 13 prefixX13 true)).sum=(69327567429120:ℤ):=by decide
theorem source05 : rows05.all sourceCheck=true:=by decide
theorem target05 : rows05.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Thirteen
