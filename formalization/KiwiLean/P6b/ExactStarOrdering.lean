import Mathlib

/-! For a star of at least two omitted comparisons, the smaller layer
should supply the repeated endpoints. -/
namespace KiwiLean.P6b
noncomputable section

private theorem desc_mono (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    a.descFactorial r ≤ b.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h r) ih

theorem repeated_smaller (r : ℕ) {s t : ℕ} (h : t ≤ s) (hr : 0 < r) :
    s*t.descFactorial r ≤ t*s.descFactorial r := by
  cases r with
  | zero => omega
  | succ r =>
    by_cases ht : t = 0
    · simp [ht]
    by_cases hs : s = 0
    · omega
    have H (n : ℕ) (hn : 0<n) :
        n.descFactorial (r+1) = n*(n-1).descFactorial r := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.succ_descFactorial_succ,Nat.succ_sub_one]
    rw [H s (Nat.pos_of_ne_zero hs),H t (Nat.pos_of_ne_zero ht)]
    calc
      _ = (s*t)*(t-1).descFactorial r := by ring
      _ ≤ (s*t)*(s-1).descFactorial r := Nat.mul_le_mul_left _ (desc_mono _ (Nat.sub_le_sub_right h 1))
      _ = _ := by ring

/-- Among all oriented pairs whose sorted sizes are coordinatewise at
least the two smallest sizes, no denominator beats the small-first one. -/
theorem smallest_pair_star_denom {r t s T S : ℕ}
    (ht : t ≤ T) (hs : s ≤ S) (hTS : T ≤ S) (hr : 0<r) :
    s*t.descFactorial r ≤ S*T.descFactorial r ∧
    s*t.descFactorial r ≤ T*S.descFactorial r := by
  have H := Nat.mul_le_mul hs (desc_mono r ht)
  exact ⟨H,H.trans (repeated_smaller r hTS hr)⟩

#print axioms smallest_pair_star_denom
end
end KiwiLean.P6b
