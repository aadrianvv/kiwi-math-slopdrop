import KiwiLean.S0047.SmallCharLift
namespace KiwiLean.S0047
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
theorem rectangle_twelve_positive_numerator : quickRowNumerator 12 (smallChar 2) [4,4,4] [6,6] true = 958003200 := by decide
end KiwiLean.S0047
