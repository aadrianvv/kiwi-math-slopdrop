import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel9x28 : List (List ℕ) := [[8,1],[9]]
theorem tenKernel9x28_mn : tenKernel9x28.all (tenCheckRow 9) = true := by decide
end KiwiLean.S0047
