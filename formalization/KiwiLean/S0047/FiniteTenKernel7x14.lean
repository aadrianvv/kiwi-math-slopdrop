import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel7x14 : List (List ℕ) := [[7]]
theorem tenKernel7x14_mn : tenKernel7x14.all (tenCheckRow 7) = true := by decide
end KiwiLean.S0047
