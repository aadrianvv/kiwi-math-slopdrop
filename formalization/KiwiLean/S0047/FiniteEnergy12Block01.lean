import KiwiLean.S0047.FinitePref12Data
import KiwiLean.S0047.FiniteClassListEnergy
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
def ep12rows01 : List (List ℕ):=[[2,2,2,2,1,1,1,1],[2,2,2,2,2,1,1],[2,2,2,2,2,2],[3,1,1,1,1,1,1,1,1,1]]
theorem ep12rows01_false : (ep12rows01.map (finiteEnergyTerm 12 prefixX12 false)).sum=(7230150989600:ℤ):=by decide
theorem ep12rows01_true : (ep12rows01.map (finiteEnergyTerm 12 prefixX12 true)).sum=(7588133229600:ℤ):=by decide
end
end KiwiLean.S0047
