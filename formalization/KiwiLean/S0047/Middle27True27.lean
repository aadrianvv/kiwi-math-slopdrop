import KiwiLean.S0047.Middle27TrueArithmetic
namespace KiwiLean.S0047.Middle27True
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem part27 : ((Middle27Single.range27 27).map stats).sum = (0, 0, 0) := by decide +kernel
#print axioms part27
end KiwiLean.S0047.Middle27True
