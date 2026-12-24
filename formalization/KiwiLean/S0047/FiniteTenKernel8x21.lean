import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
def tenKernel8x21 : List (List ℕ) := [[8]]
theorem tenKernel8x21_mn : tenKernel8x21.all (tenCheckRow 8) = true := by decide
end KiwiLean.S0047
