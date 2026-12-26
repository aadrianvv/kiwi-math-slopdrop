import KiwiLean.S0047.Middle27TrueArithmetic
namespace KiwiLean.S0047.Middle27True
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part1 : ((Middle27Single.range27 1).map stats).sum = (0, 2674440, 0) := by decide +kernel
#print axioms part1
end KiwiLean.S0047.Middle27True
