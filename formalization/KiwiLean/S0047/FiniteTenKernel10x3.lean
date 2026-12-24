import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x3 : List (List ℕ) := [[2,2,2,1,1,1,1],[2,2,2,2,1,1],[2,2,2,2,2]]
theorem tenKernel10x3_mn : tenKernel10x3.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x3_sectors : tenKernel10x3.all tenSectorCheck = true := by decide
end KiwiLean.S0047
