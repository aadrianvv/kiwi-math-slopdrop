import KiwiLean.WestDiagonal.WestEGFAssembly
import KiwiLean.WestDiagonal.WestEulerianRiccati
import KiwiLean.WestDiagonal.WestSmallActual

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "A" => westEulerianEGF
local notation "x" => (PowerSeries.C (Polynomial.X : R))

/-- The remaining premise is exactly the bad-word enumeration. The actual
Eulerian generating function and the exceptional dimensions are proved here. -/
theorem zhangKitaevFormula_of_bad_EGF
    (hCount : westBadEGF = countedProfilePolynomial A (1-x+x*A)
      (A-1-2*westHalfZ-2*(1+x)*westHalfZ^2)
      (2*westHalfZ) (2*(1+x)*westHalfZ^2) x) :
    ZhangKitaevFormula := by
  intro n hn
  by_cases H : 8 ≤ n
  · exact westFormula_of_profile_identity westEulerianRiccati hCount n H
  · exact westFormula_four_fourths_small n hn (by omega)

#print axioms zhangKitaevFormula_of_bad_EGF
end KiwiLean.Wave56_7
