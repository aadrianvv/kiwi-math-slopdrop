import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x24 : List (List ℕ) := [[5,2,1,1,1],[5,2,2,1],[5,3,1,1]]
theorem tenKernel10x24_mn : tenKernel10x24.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x24_sectors : tenKernel10x24.all tenSectorCheck = true := by decide
end KiwiLean.S0047
