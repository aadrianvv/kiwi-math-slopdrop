import KiwiLean.WestDiagonal.WestTallyCertificate
import KiwiLean.WestDiagonal.WestFullBridge

/-! No external enumeration premise remains: the exact length and descent
counts are derived from the recursively defined West stack-sorting map. -/

namespace KiwiLean.Wave56_7

/-- The Zhang–Kitaev coefficient identity for the actual West sorting map. -/
theorem zhangKitaevFormula_verified : ZhangKitaevFormula :=
  westFormula_of_tally tallyPrefixSum_certificate

/-- The entire n−4 diagonal, proved for the actual descent polynomial. -/
theorem west_diagonal_verified :
    westDescentPoly 4 0 = 1 ∧ ∀ n ≥ 5, DistinctNegativeRoots (westDescentPoly n (n-4)) (n-1) :=
  west_diagonal zhangKitaevFormula_verified

#print axioms zhangKitaevFormula_verified
#print axioms west_diagonal_verified

end KiwiLean.Wave56_7
