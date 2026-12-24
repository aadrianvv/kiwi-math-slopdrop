import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel6x0 : List (List ℕ) := [[1,1,1,1,1,1],[2,1,1,1,1],[2,2,1,1],[2,2,2],[3,1,1,1],[3,2,1],[3,3]]
theorem tenKernel6x0_mn : tenKernel6x0.all (tenCheckRow 6) = true := by decide
end KiwiLean.S0047
