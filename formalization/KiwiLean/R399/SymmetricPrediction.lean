import KiwiLean.R399.RowBudget

/-! R399 §6: replace differing predictions in opposite directions by
one majority value. This does not touch already symmetric entries. -/

namespace KiwiLean.R399

variable {Q : Type*}

def symmetricPrediction (old : Q → Q → Bool) (ones : Q → Q → ℕ)
    (size : Q → ℕ) (u v : Q) : Bool :=
  if old u v = old v u then old u v else decide (size u * size v ≤ 2 * ones u v)

theorem symmetricPrediction_symm (old : Q → Q → Bool) (ones : Q → Q → ℕ)
    (size : Q → ℕ) (hs : ∀ u v, ones u v = ones v u) (u v : Q) :
    symmetricPrediction old ones size u v = symmetricPrediction old ones size v u := by
  by_cases h : old u v = old v u
  · simpa only [symmetricPrediction,ite_eq_left h,ite_eq_left h.symm] using h
  · have h' : old v u ≠ old u v := Ne.symm h
    simp only [symmetricPrediction,ite_eq_right h,ite_eq_right h']
    rw [Nat.mul_comm (size v) (size u), ← hs u v]

/-- Every changed direction has at least half the pairs disagreeing
with the old prediction, using the count of ones or its complement. -/
theorem symmetricPrediction_charge (old : Q → Q → Bool) (ones : Q → Q → ℕ)
    (size : Q → ℕ) (u v : Q)
    (hc : old u v ≠ symmetricPrediction old ones size u v) :
    size u * size v ≤ 2 * (if old u v then size u * size v - ones u v else ones u v) := by
  have hn : old u v ≠ old v u := by
    intro he
    exact hc (by rw [symmetricPrediction,ite_eq_left he])
  rw [symmetricPrediction,ite_eq_right hn] at hc
  by_cases h : size u * size v ≤ 2 * ones u v
  · simp only [decide_eq_true h, Bool.not_eq_true] at hc
    simpa only [hc, Bool.false_eq_true, ite_false] using h
  · simp only [decide_eq_false h, Bool.not_eq_false] at hc
    simp only [hc, ite_true]
    omega

#print axioms symmetricPrediction_symm
#print axioms symmetricPrediction_charge

end KiwiLean.R399
