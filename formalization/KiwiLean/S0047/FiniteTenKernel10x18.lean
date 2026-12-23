import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x18 : List (List ℕ) := [[4,3,1,1,1],[4,3,2,1],[4,3,3]]
theorem tenKernel10x18_mn : tenKernel10x18.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x18_sectors : tenKernel10x18.all tenSectorCheck = true := by decide
end KiwiLean.S0047
