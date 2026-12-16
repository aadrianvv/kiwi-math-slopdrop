import KiwiLean.R189.MatchedPrimalDualPeel
import KiwiLean.R189.PeelRadiusBudget

/-!
# Actual width budget for the matched two-rank recursion

Recording the two lost ranks at each step gives the exact prescribed
width and an absolute positive uniform lower bound at every rank.
-/

namespace KiwiLean.R189.MatchedWidthBudget

open PeelRadiusBudget MatchedPrimalDualPeel
noncomputable section

/-- Ranks already visited lie strictly above the current rank. -/
def Eligible (n h : ℕ) (σ : ℝ) : Prop :=
  h ≤ n ∧ ∃ visited : Finset ℕ, visited ⊆ Finset.Ioc h n ∧ σ = scaleAt n visited

theorem eligible_initial (n : ℕ) : Eligible n n (1 / ((n : ℝ) + 1)^2) := by
  exact ⟨le_rfl, ∅, Finset.empty_subset _, (scaleAt_empty n).symm⟩

theorem eligible_advance {n h : ℕ} {σ : ℝ} (large : 8194 ≤ h)
    (entry : Eligible n h σ) : Eligible n (h-2) (scaleAfterTwo h σ) := by
  obtain ⟨hbound, visited, hvisited, rfl⟩ := entry
  have topFresh : h ∉ visited := fun hm => (Nat.lt_irrefl h) (Finset.mem_Ioc.mp (hvisited hm)).1
  have bottomFresh : h-1 ∉ insert h visited := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hin
    · omega
    · have after := (Finset.mem_Ioc.mp (hvisited hin)).1
      omega
  refine ⟨by omega, insert (h-1) (insert h visited), ?_, ?_⟩
  · intro x hx
    apply Finset.mem_Ioc.mpr
    rcases Finset.mem_insert.mp hx with rfl | rest
    · exact ⟨by omega, by omega⟩
    · rcases Finset.mem_insert.mp rest with rfl | rest
      · exact ⟨by omega, by omega⟩
      · obtain ⟨after, before⟩ := Finset.mem_Ioc.mp (hvisited rest)
        exact ⟨by omega, before⟩
  · rw [scaleAt_insert bottomFresh, scaleAt_insert topFresh]
    rfl

theorem eligible_lower {n h : ℕ} {σ : ℝ} (positive : 0 < n) (entry : Eligible n h σ) :
    Real.exp (-100) / ((n : ℝ)+1)^102 ≤ σ := by
  obtain ⟨_, visited, hvisited, rfl⟩ := entry
  apply scaleAt_uniform_lower positive
  intro x hx
  obtain ⟨after, before⟩ := Finset.mem_Ioc.mp (hvisited hx)
  exact Finset.mem_Icc.mpr ⟨by omega, before⟩

end

end KiwiLean.R189.MatchedWidthBudget
