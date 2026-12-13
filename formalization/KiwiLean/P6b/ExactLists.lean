import KiwiLean.P6b.ExactSortedRule
import KiwiLean.P6b.ExactMaximumTheorem
import KiwiLean.P6b.ExactMinimumTheorem
import KiwiLean.P6b.ExactMinimumAttained
import KiwiLean.P6b.ExactPivotBlock

/-! Exact eventual linear-extension lists in the dense and complementary
regimes. Each sorted size vector gives one pair of scores. Optimize the
coordinates separately; a tie retains every winning order recipe. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Filter Finset

theorem sorted_table {k : ℕ} (hk : 2 ≤ k) (p : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    z ∈ sortedScores k p n ↔ ∃ m : Fin k → ℕ, Monotone m ∧
      (∀ i, 0 < m i) ∧ (∑ i, m i) = n ∧ admissibleSizes hk m p n ∧
      z = pairedScore hk m p n := by
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨m,hm,(sorted_rule hk hm).mp h⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨m,hm,(sorted_rule hk hm).mpr h⟩

theorem paired_attainment {k n : ℕ} {p : ℝ} {z : ℝ × ℝ} (hk : 1 ≤ k)
    (hz : z ∈ sortedScores k p n) :
    (∃ u, Realizes n (targetEdges p n) u ∧ (u:ℝ) = z.1) ∧
    (∃ l, Realizes n (n.choose 2 - targetEdges p n) l ∧ (l:ℝ) = z.2) := by
  obtain ⟨_,_,h⟩ := hz
  exact ⟨maximum_score_attained h.membership.1,minimum_score_attained hk h.membership.2⟩

variable {p : ℝ}

theorem parts_ge_two (hp : 0 < p) (hp' : p ≤ 1/2) : 2 ≤ ⌈1/p⌉₊ := by
  have hh : (1:ℝ) < 1/p := (lt_div_iff₀ hp).mpr (by linarith only [hp'])
  exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; exact hh))

/-- No effective threshold on the vertex count is asserted.
Neither order recipe refers to an extension count. -/
theorem exact_lists (hp : 0 < p) (hp' : p ≤ 1/2) :
    let k := ⌈1/p⌉₊
    let hk : 2 ≤ k := parts_ge_two hp hp'
    ∀ᶠ n : ℕ in atTop,
      (∀ z, z ∈ sortedScores k p n ↔ ∃ m : Fin k → ℕ, Monotone m ∧
        (∀ i, 0 < m i) ∧ (∑ i, m i) = n ∧ admissibleSizes hk m p n ∧
        z = pairedScore hk m p n) ∧
      ((sortedScores k p n).Finite ∧ (sortedScores k p n).ncard ≤ (n+1)^k) ∧
      (∀ z ∈ sortedScores k p n,
        (∃ u, Realizes n (targetEdges p n) u ∧ (u:ℝ) = z.1) ∧
        (∃ l, Realizes n (n.choose 2 - targetEdges p n) l ∧ (l:ℝ) = z.2)) ∧
      IsGreatest (Prod.fst '' sortedScores k p n) (fPlus n (1-p):ℝ) ∧
      IsLeast (Prod.snd '' sortedScores k p n) (fMinus n p:ℝ) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V], Fintype.card V = n →
        (((1-p)*(n.choose 2:ℝ) ≤ comparisons V ∧ extensions V = fPlus n (1-p)) ↔
          ∃ x, MaximumRecipe (V := V) k p x ∧ IsGreatest (Prod.fst '' sortedScores k p n) x) ∧
        (((comparisons V:ℝ) ≤ p*(n.choose 2:ℝ) ∧ extensions V = fMinus n p) ↔
          ∃ y, MinimumRecipe V k p y ∧ IsLeast (Prod.snd '' sortedScores k p n) y) := by
  let k := ⌈1/p⌉₊
  have hk : 2 ≤ k := parts_ge_two hp hp'
  have hk' : 1 ≤ k := by omega
  filter_upwards [maximum_theorem hp hp',minimum_theorem hp hp'] with n hmax hmin
  refine ⟨sorted_table hk p n,sorted_score_count hk p n,fun _ hz ↦ paired_attainment hk' hz,?_⟩
  rw [sorted_maximum,sorted_minimum hk']
  refine ⟨hmax.1,hmin.1,?_⟩
  intro V fv dv pv hv
  exact ⟨hmax.2 V hv,hmin.2 V hv⟩

#print axioms paired_attainment
#print axioms exact_lists
end KiwiLean.P6b.Exact
