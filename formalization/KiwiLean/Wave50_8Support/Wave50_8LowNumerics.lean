module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Wave50_8

/-- After removal of the identity term the signed Möbius mass is −1.
The standard row sees that mass, the pair row sees only the involution,
and the exterior row is a constant plus an involution correction. -/
theorem low_character_sums (S : Finset ℕ) (u : ℕ → ℝ) (n : ℝ)
    (hu : ∑ d ∈ S, u d = -1) :
    (∑ d ∈ S, u d * (-1)) = 1 ∧
    (∑ d ∈ S, u d * (if d=2 then n/2 else 0)) = (if 2∈S then u 2 * (n/2) else 0) ∧
    (∑ d ∈ S, u d * (1 - if d=2 then n/2 else 0)) =
      -1 - (if 2∈S then u 2 * (n/2) else 0) := by
  have H (d : ℕ) : u d * (if d=2 then n/2 else 0) =
      if d=2 then u 2*(n/2) else 0 := by split <;> simp_all
  have H2 : (∑ d ∈ S, u d * (if d=2 then n/2 else 0)) =
      (if 2∈S then u 2*(n/2) else 0) := by simp_rw [H]; simp
  refine ⟨?_,H2,?_⟩
  · rw [← Finset.sum_mul,hu]
    norm_num
  · simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hu,H2]

theorem low_normalized_even_bound (n : ℝ) (hn : 10 ≤ n) :
    1/(n-1) ≤ 1/n+10/n^2 ∧
    1/(n-3) ≤ 1/n+10/n^2 ∧
    (n+2)/((n-1)*(n-2)) ≤ 1/n+10/n^2 := by
  have h1 : 0 < n-1 := by linarith
  have h2 : 0 < n-2 := by linarith
  have h3 : 0 < n-3 := by linarith
  have h5 : 0 < n-5 := by linarith
  have hN : 0 < n := by linarith
  have H : 1/(n-5) ≤ 1/n+10/n^2 := by
    field_simp [h5.ne',hN.ne']
    nlinarith
  refine ⟨?_,?_,?_⟩
  · exact (one_div_le_one_div_of_le h5 (by linarith : n-5 ≤ n-1)).trans H
  · exact (one_div_le_one_div_of_le h5 (by linarith : n-5 ≤ n-3)).trans H
  · apply le_trans _ H
    field_simp [h5.ne',h1.ne',h2.ne'] 
    nlinarith

theorem low_normalized_odd_bound (n : ℝ) (hn : 4 ≤ n) :
    2/((n-1)*(n-2)) ≤ 1/(n-1) := by
  have h1 : 0 < n-1 := by linarith
  have h2 : 0 < n-2 := by linarith
  field_simp [h1.ne',h2.ne']
  nlinarith

#print axioms low_character_sums
#print axioms low_normalized_even_bound
#print axioms low_normalized_odd_bound
end KiwiLean.Wave50_8
