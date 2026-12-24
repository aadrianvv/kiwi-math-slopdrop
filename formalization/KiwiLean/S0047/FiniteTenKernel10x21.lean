import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x21 : List (List ℕ) := [[4,4,1,1],[4,4,2],[5,1,1,1,1,1]]
theorem tenKernel10x21_mn : tenKernel10x21.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x21_sectors : tenKernel10x21.all tenSectorCheck = true := by decide
end KiwiLean.S0047
