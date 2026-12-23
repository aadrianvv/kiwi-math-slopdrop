import KiwiLean.S0047.FiniteTenChecks
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
theorem lastTenRow1_mn : tenCheckRow 10 [9,1] = true := by decide
theorem lastTenRow1_sectors : tenSectorCheck [9,1] = true := by decide
end KiwiLean.S0047
