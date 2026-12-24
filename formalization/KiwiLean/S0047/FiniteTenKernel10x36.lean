import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel10x36 : List (List ℕ) := [[7,2,1],[7,3],[8,1,1]]
theorem tenKernel10x36_mn : tenKernel10x36.all (tenCheckRow 10) = true := by decide
theorem tenKernel10x36_sectors : tenKernel10x36.all tenSectorCheck = true := by decide
end KiwiLean.S0047
