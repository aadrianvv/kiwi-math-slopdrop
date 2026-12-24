import KiwiLean.S0047.QuickExactRank
namespace KiwiLean.S0047
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
theorem rect_4_true_numerator : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [3,3,3,3] true = (2*Nat.factorial 12:ℤ)*2 := by decide
end KiwiLean.S0047
