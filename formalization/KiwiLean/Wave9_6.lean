module

public import KiwiLean.Wave9_6MatchingAssembly
public import KiwiLean.Wave9_6MatchingThree
public import KiwiLean.Wave9_6Ramsey

/-! The sharp asymptotic three-colour threshold for prescribed odd cycles with at most
two colour changes. -/
public section
namespace KiwiLean.Wave9_6
open Filter Topology

theorem reduced_matching : LocalMatchingAsymptotic := by
  apply local_matching_of_large_three
  intro V _ _ G S σ P b hb hlarge
  obtain ⟨C,D,M,he,hm,_,hn⟩ := three_eligible_matching P hb hlarge
  exact ⟨C,D,M,he,hm,hn⟩

theorem odd_ramsey_bounds (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ n₀, ∀ n ≥ n₀, n%2 = 1 →
      (3*n-4)/2 < fewChangeRamsey n ∧ (fewChangeRamsey n : ℝ) ≤ (3/2+ξ)*n :=
  odd_ramsey_bounds_of_reduced (reduced_walk_of_local_matching reduced_matching) ξ hξ

theorem odd_ramsey_limit :
    Tendsto (fun s : ℕ => (fewChangeRamsey (2*s+3) : ℝ)/(2*s+3 : ℕ))
      atTop (𝓝 ((3:ℝ)/2)) :=
  odd_ramsey_limit_of_reduced (reduced_walk_of_local_matching reduced_matching)

#print axioms reduced_matching
#print axioms odd_ramsey_bounds
#print axioms odd_ramsey_limit
end KiwiLean.Wave9_6
