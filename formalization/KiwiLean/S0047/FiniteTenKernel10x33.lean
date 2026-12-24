import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x33 : List (List ℕ) := [[6,3,1],[6,4],[7,1,1,1]]
theorem tenKernel10x33_mn : tenKernel10x33.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x33_sectors : tenKernel10x33.all tenSectorCheck = true := by decide
end KiwiLean.S0047
