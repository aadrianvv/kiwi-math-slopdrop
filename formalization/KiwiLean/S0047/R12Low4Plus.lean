import KiwiLean.S0047.TwelveFourClassJoin
import KiwiLean.S0047.QuickExactRank
namespace KiwiLean.S0047
theorem rect_4_true_numerator : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [3,3,3,3] true = (2*Nat.factorial 12:ℤ)*2:=TwelveFour.num_1_true
end KiwiLean.S0047
