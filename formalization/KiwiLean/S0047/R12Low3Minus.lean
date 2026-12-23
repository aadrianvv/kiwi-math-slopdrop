import KiwiLean.S0047.QuickExactRank
namespace KiwiLean.S0047
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
theorem rect_3_false_numerator : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [4,4,4] false = (2*Nat.factorial 12:ℤ)*2 := by decide
end KiwiLean.S0047
