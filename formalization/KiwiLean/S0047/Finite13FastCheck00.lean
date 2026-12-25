import KiwiLean.S0047.Finite13FastData
namespace KiwiLean.S0047.Thirteen
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
def rows00:List (List ℕ):=[[1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem energy00_false : (rows00.map (finiteEnergyTerm 13 prefixX13 false)).sum=(65790321134137600:ℤ):=by decide
theorem energy00_true : (rows00.map (finiteEnergyTerm 13 prefixX13 true)).sum=(65806754335305984:ℤ):=by decide
theorem source00 : rows00.all sourceCheck=true:=by decide
theorem target00 : rows00.all targetCheck=true:=by decide
end
end KiwiLean.S0047.Thirteen
