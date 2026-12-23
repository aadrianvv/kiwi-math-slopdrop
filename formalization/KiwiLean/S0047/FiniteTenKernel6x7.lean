import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel6x7 : List (List ℕ) := [[4,1,1],[4,2],[5,1],[6]]
theorem tenKernel6x7_mn : tenKernel6x7.all (tenCheckRow 6) = true := by decide
end KiwiLean.S0047
