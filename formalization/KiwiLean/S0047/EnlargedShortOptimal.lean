import KiwiLean.S0047.EnlargedTwelveHighActual
import KiwiLean.S0047.EnlargedTenThroughNine
import KiwiLean.S0047.BaseCover9Closed
import KiwiLean.S0047.EnlargedAdaptiveIndexComplete

/-! Unconditional optimality for all of index twelve and the first five
admissible radii at ten. The finite cyclic and balanced-arm bases and
the boundary branches all refer to the prescribed large tableau. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

theorem twelve_index_optimal (n : ℕ) (hn : 65 ≤ n) (hm : parityIndex n = 12) :
    OptimalSplitSource (largeTableau n hn) :=
  TwelveResidual.optimal_of_levels hn hm BaseCert.verified_regular_8
    BaseCert.verified_regular_9 (optimal_of_high_nonhooks n hn)

theorem ten_index_optimal_through_nine (n : ℕ) (hn : 65 ≤ n)
    (hm : parityIndex n = 10) (small : armRadius n ≤ 9) :
    OptimalSplitSource (largeTableau n hn) :=
  optimal_of_high_nonhooks n hn (TenWide.ten_high_through_nine hn hm small)

#print axioms twelve_index_optimal
#print axioms ten_index_optimal_through_nine
end
end KiwiLean.S0047
