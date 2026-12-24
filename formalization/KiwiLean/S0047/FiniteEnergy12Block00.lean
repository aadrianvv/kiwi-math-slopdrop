import KiwiLean.S0047.FinitePref12Data
import KiwiLean.S0047.FiniteClassListEnergy
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
def ep12rows00 : List (List ℕ):=[[1,1,1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1],[2,2,2,1,1,1,1,1,1]]
theorem ep12rows00_false : (ep12rows00.map (finiteEnergyTerm 12 prefixX12 false)).sum=(3515427056680000:ℤ):=by decide
theorem ep12rows00_true : (ep12rows00.map (finiteEnergyTerm 12 prefixX12 true)).sum=(3518149653480000:ℤ):=by decide
end
end KiwiLean.S0047
