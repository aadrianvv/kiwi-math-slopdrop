import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel8x7 : List (List ℕ) := [[3,2,2,1],[3,3,1,1],[3,3,2],[4,1,1,1,1],[4,2,1,1],[4,2,2],[4,3,1]]
theorem tenKernel8x7_mn : tenKernel8x7.all (tenCheckRow 8) = true := by decide
end KiwiLean.S0047
