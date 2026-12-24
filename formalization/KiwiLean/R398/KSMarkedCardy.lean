import KiwiLean.R398.KSHexThrough
import KiwiLean.R398.KSHexFourth

/-!
# Quantitative Cardy tests for the two marked families

The finite partner observable has all three side values, the exact
fourth crossing value, and cyclic through-star order. These give the
two marked crossing estimates used by the radial exploration.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

theorem markedCardy : MarkedCardy :=
  KS.Hex.marked_of_boundary KS.Hex.boundaryPairs_actual KS.Hex.fourthPair_actual

end KiwiLean.R398.Arm.Transform.Stop.Peel
