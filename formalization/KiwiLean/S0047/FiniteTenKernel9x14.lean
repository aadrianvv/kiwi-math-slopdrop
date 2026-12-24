import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel9x14 : List (List ℕ) := [[4,2,2,1],[4,3,1,1],[4,3,2],[4,4,1],[5,1,1,1,1],[5,2,1,1],[5,2,2]]
theorem tenKernel9x14_mn : tenKernel9x14.all (tenCheckRow 9) = true := by decide
end KiwiLean.S0047
