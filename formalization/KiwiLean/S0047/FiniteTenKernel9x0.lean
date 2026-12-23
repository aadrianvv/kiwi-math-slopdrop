import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel9x0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1],[2,2,1,1,1,1,1],[2,2,2,1,1,1],[2,2,2,2,1],[3,1,1,1,1,1,1],[3,2,1,1,1,1]]
theorem tenKernel9x0_mn : tenKernel9x0.all (tenCheckRow 9) = true := by decide
end KiwiLean.S0047
