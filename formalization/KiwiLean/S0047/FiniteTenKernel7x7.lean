import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel7x7 : List (List ℕ) := [[3,3,1],[4,1,1,1],[4,2,1],[4,3],[5,1,1],[5,2],[6,1]]
theorem tenKernel7x7_mn : tenKernel7x7.all (tenCheckRow 7) = true := by decide
end KiwiLean.S0047
