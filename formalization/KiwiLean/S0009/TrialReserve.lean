import KiwiLean.S0009.TrialBudget

/-! A bounded nonincreasing potential, including the diagonal
contribution and the exceptional starting index zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

def reserve (D c : ℝ) (a : ℕ → ℝ) (m n : ℕ) :=
  if n ≤ m then 1 + budgetMax D c else if m = 0 then 0 else budget D c a m (n-1)

variable {D c : ℝ} {a : ℕ → ℝ}

lemma reserve_nonneg (dp : 0 < D) (cp : 0 < c) (a : ℕ → ℝ) (m n : ℕ) :
    0 ≤ reserve D c a m n := by
  unfold reserve
  split
  · unfold budgetMax;positivity
  split
  · exact le_rfl
  exact budget_nonneg dp cp _ _ _

lemma reserve_diag (dp : 0 < D) (cp : 0 < c) (a : ℕ → ℝ) (m : ℕ) :
    1 ≤ reserve D c a m m - reserve D c a m (m+1) := by
  simp only [reserve,le_refl,ite_true,Nat.not_succ_le_self,ite_false,Nat.add_sub_cancel]
  split
  · have H : 0 < budgetMax D c := by unfold budgetMax;positivity
    linarith
  · rename_i h
    rw [budget_initial (Nat.pos_of_ne_zero h)]
    linarith

lemma reserve_drop (dp : 0 < D) (cp : 0 < c) (inc : Monotone a) (pos : ∀ i, 0 < a i)
    (m n : ℕ) :
    let b := reserve D c a m n - reserve D c a m (n+1)
    0 ≤ b ∧ (m < n → (n:ℝ) ≤ D*m*(a n)^4 →
      weight n (a n) * exp (-(c*penalty m n (a n))) ≤ b) := by
  dsimp only
  rcases lt_trichotomy n m with q|q|q
  · simp [reserve,q.le,Nat.succ_le_of_lt q,not_lt_of_ge q.le]
  · subst n
    exact ⟨zero_le_one.trans (reserve_diag dp cp a m),fun h => (lt_irrefl _ h).elim⟩
  have n0 : 0 < n := Nat.zero_lt_of_lt q
  by_cases e : m = 0
  · subst m
    simp [reserve,n0.ne',n0]
  have p := Nat.pos_of_ne_zero e
  cases n with
  | zero => omega
  | succ n =>
    have B := budget_drop dp cp inc pos p (Nat.le_of_lt_succ q)
    rw [reserve,reserve,ite_eq_right (not_le_of_gt q),ite_eq_right (by omega : ¬ n+1+1 ≤ m),
      ite_eq_right e,ite_eq_right e,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact ⟨B.1,fun _ h => B.2 (by simpa only [Nat.cast_add,Nat.cast_one] using h)⟩

lemma reserve_high (dp : 0 < D) (cp : 0 < c) (inc : Monotone a) (pos : ∀ i, 0 < a i)
    (m n : ℕ) : reserve D c a m n ≤ 1 + budgetMax D c := by
  induction n with
  | zero => simp [reserve]
  | succ n h => exact (sub_nonneg.mp (reserve_drop dp cp inc pos m n).1).trans h

end KiwiLean.S0009
