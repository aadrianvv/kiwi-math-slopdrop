import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x9 : List (List ℕ) := [[3,2,2,2,1],[3,3,1,1,1,1],[3,3,2,1,1]]
theorem tenKernel10x9_mn : tenKernel10x9.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x9_sectors : tenKernel10x9.all tenSectorCheck = true := by decide
end KiwiLean.S0047
