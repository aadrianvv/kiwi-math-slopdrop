import KiwiLean.S0047.CompactSmallChar
import KiwiLean.S0047.SmallHookLift
namespace KiwiLean.S0047
theorem compact_eq_fast (j:ℕ) : compactChar j = fastSmallChar j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [compactChar,fastSmallChar,ih]; rfl
theorem compactChar_correct (j:ℕ) : RowEvaluatorCorrect (10+j) (compactChar j) := by
  rw [compact_eq_fast]
  exact fastSmallChar_correct j
#print axioms compactChar_correct
end KiwiLean.S0047
