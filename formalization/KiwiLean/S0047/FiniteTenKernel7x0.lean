import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel7x0 : List (List ℕ) := [[1,1,1,1,1,1,1],[2,1,1,1,1,1],[2,2,1,1,1],[2,2,2,1],[3,1,1,1,1],[3,2,1,1],[3,2,2]]
theorem tenKernel7x0_mn : tenKernel7x0.all (tenCheckRow 7) = true := by decide
end KiwiLean.S0047
