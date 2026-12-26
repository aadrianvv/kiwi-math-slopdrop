import KiwiLean.S0009.TrialLong

/-! A telescoping bound for all nearby future trials.
It applies directly in integer time and needs no thinning of the level
sequence, including at a jump. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

def budget (D c : ℝ) (a : ℕ → ℝ) (m n : ℕ) : ℝ :=
  2/c * exp (-(c*penalty m n (a n))) + 48*D/c^3 * ((m:ℝ)/n)

def budgetMax (D c : ℝ) : ℝ := 2/c + 48*D/c^3

variable {a : ℕ → ℝ} {D c : ℝ} {m n : ℕ}

lemma budget_nonneg (dp : 0 < D) (cp : 0 < c) (a : ℕ → ℝ) (m n : ℕ) :
    0 ≤ budget D c a m n := by unfold budget;positivity

lemma budget_initial (p : 0 < m) (a : ℕ → ℝ) (D c : ℝ) :
    budget D c a m m = budgetMax D c := by
  simp [budget,penalty,div_self (show (m:ℝ) ≠ 0 by positivity),budgetMax]

lemma budget_drop (dp : 0 < D) (cp : 0 < c) (inc : Monotone a) (pos : ∀ i, 0 < a i)
    (p : 0 < m) (q : m ≤ n) :
    let B := budget D c a m n - budget D c a m (n+1)
    0 ≤ B ∧ ((n:ℝ)+1 ≤ D*m*(a (n+1))^4 →
      weight (n+1) (a (n+1)) * exp (-(c*penalty m (n+1) (a (n+1)))) ≤ B) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast p.trans_le q
  have st := penalty_step p q (pos n).le (inc (Nat.le_succ n))
  have up : penalty m n (a n) ≤ penalty m (n+1) (a (n+1)) :=
    sub_nonneg.mp ((by positivity : 0 ≤ a (n+1)^2*m/(n*(n+1:ℝ))).trans st)
  let F (i : ℕ) := exp (-(c*penalty m i (a i)))
  have f : F (n+1) ≤ F n := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left up cp.le))
  have g : (m:ℝ)/(n+1:ℝ) ≤ m/n := by gcongr;linarith
  have L := mul_nonneg (show 0 ≤ 2/c by positivity) (sub_nonneg.mpr f)
  have R := mul_nonneg (show 0 ≤ 48*D/c^3 by positivity) (sub_nonneg.mpr g)
  have K : budget D c a m n - budget D c a m (n+1) =
      2/c*(F n - F (n+1)) + 48*D/c^3*((m:ℝ)/n - m/(n+1:ℝ)) := by
    unfold budget F
    push_cast
    ring
  dsimp only
  rw [K]
  refine ⟨add_nonneg L R,fun u => ?_⟩
  rcases lt_or_ge n (2*m) with b|b
  · exact (short_penalty p q b (pos n).le (inc (Nat.le_succ n)) cp).trans
      (le_add_of_nonneg_right R)
  exact (long_penalty p q (by omega) (pos _) cp dp u).trans (le_add_of_nonneg_left L)

end KiwiLean.S0009
