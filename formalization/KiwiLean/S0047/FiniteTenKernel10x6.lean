import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x6 : List (List ℕ) := [[3,1,1,1,1,1,1,1],[3,2,1,1,1,1,1],[3,2,2,1,1,1]]
theorem tenKernel10x6_mn : tenKernel10x6.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x6_sectors : tenKernel10x6.all tenSectorCheck = true := by decide
end KiwiLean.S0047
