import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel9x21 : List (List ℕ) := [[5,3,1],[5,4],[6,1,1,1],[6,2,1],[6,3],[7,1,1],[7,2]]
theorem tenKernel9x21_mn : tenKernel9x21.all (tenCheckRow 9) = true := by decide
end KiwiLean.S0047
