import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x0 : List (List ℕ) := [[1,1,1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1]]
theorem tenKernel10x0_mn : tenKernel10x0.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x0_sectors : tenKernel10x0.all tenSectorCheck = true := by decide
end KiwiLean.S0047
