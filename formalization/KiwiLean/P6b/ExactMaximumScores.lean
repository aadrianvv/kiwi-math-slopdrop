import KiwiLean.P6b.ExactMinimumValues

/-! The finite size-list scores for the exact maximum. -/
namespace KiwiLean.P6b.Exact

open KiwiLean.P6a Finset
noncomputable section

def layerBase {I : Type} [Fintype I] (m : I → ℕ) : ℝ :=
  ∏ i, ((m i).factorial:ℝ)

def starGain (s t d : ℕ) : ℝ :=
  (d:ℝ)/((s:ℝ)*((t:ℝ)-d+1))

def maximumScores (k : ℕ) (p : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i) = n ∧
    ((∃ (i : Fin k) (h : ℕ), h+1 ≤ m i ∧
        crossCount m + h = targetEdges p n ∧ x = layerBase m/((h:ℝ)+1)) ∨
    ∃ (a b : Fin k) (d : ℕ), a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) ∧
      1 ≤ d ∧ d ≤ m b ∧ crossCount m = targetEdges p n + d ∧
      x = layerBase m*(1+starGain (m a) (m b) d))}

theorem upper_from_exact_score (p : ℝ) {k n : ℕ} {x : ℝ}
    (W : ∀ x ∈ maximumScores k p n,
      ∃ l, Realizes n (targetEdges p n) l ∧ (l:ℝ) = x)
    (hx : x ∈ maximumScores k p n) : x ≤ fPlus n (1-p) := by
  obtain ⟨l,hr,rfl⟩ := W x hx
  exact_mod_cast (le_csSup (bounded_extensions n (1-p)) ⟨targetEdges p n,hr,
    Nat.le_ceil ((1-p)*(n.choose 2:ℝ))⟩ : l ≤ fPlus n (1-p))

end
end KiwiLean.P6b.Exact
