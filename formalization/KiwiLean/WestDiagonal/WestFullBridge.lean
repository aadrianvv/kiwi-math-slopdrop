import KiwiLean.WestDiagonal.WestTallyPolynomial
import KiwiLean.WestDiagonal.WestTotalProfileWeight
import KiwiLean.Wave56_7

namespace KiwiLean.Wave56_7

theorem westFormula_of_tally (h : (tallyPrefixes.map fastTallyPrefix).sum =
    Nat.ofDigits tallyRadix tallyFrequencies) : ZhangKitaevFormula := by
  apply zhangKitaevFormula_of_profile_tally
  intro K _ a q s z v x
  exact ((allProfileLeaves_tally h).map (westMonomial a q s z v x)).sum_eq.trans
    (tallyExpected_monomial_eq a q s z v x)

end KiwiLean.Wave56_7
