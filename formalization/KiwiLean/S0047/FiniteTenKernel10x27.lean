import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x27 : List (List ℕ) := [[5,3,2],[5,4,1],[5,5]]
theorem tenKernel10x27_mn : tenKernel10x27.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x27_sectors : tenKernel10x27.all tenSectorCheck = true := by decide
end KiwiLean.S0047
