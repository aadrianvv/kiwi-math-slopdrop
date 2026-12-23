import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
theorem lastTenRow0_mn : tenCheckRow 10 [8,2] = true := by decide
theorem lastTenRow0_sectors : tenSectorCheck [8,2] = true := by decide
end KiwiLean.S0047
