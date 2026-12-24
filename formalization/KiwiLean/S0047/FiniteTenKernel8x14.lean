import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel8x14 : List (List ℕ) := [[4,4],[5,1,1,1],[5,2,1],[5,3],[6,1,1],[6,2],[7,1]]
theorem tenKernel8x14_mn : tenKernel8x14.all (tenCheckRow 8) = true := by decide
end KiwiLean.S0047
