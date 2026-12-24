import KiwiLean.R404.Dec23EuclideanCellCoordinates
import Mathlib.Algebra.Order.Round

/-! Isolated elementary lattice geometry used by the physical R404 chunk. -/
noncomputable section
open Set Metric
namespace KiwiLean.R404.Triangular.FiniteHexChart
theorem site_adjacent_zero_of_sq_lt_two {u : Site} (hu : u ≠ 0) (h : euclideanRadius u^2 < 2) :
    adjacent 0 u := by
  rcases u with ⟨a,b⟩
  rw [euclideanRadius_sq] at h
  have hz : a^2+a*b+b^2 < (2:ℤ) := by exact_mod_cast h
  have h₁ : 3*a^2 ≤ 4*(a^2+a*b+b^2) := by nlinarith only [sq_nonneg (a+2*b)]
  have h₂ : 3*b^2 ≤ 4*(a^2+a*b+b^2) := by nlinarith only [sq_nonneg (2*a+b)]
  have hsmall (i : ℤ) (hi : 3*i^2 < 8) : -1 ≤ i ∧ i ≤ 1 := by
    constructor
    · by_contra! h'
      have H : 0 ≤ (i+2)*(i-2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith only [hi,H]
    · by_contra! h'
      have H : 0 ≤ (i+2)*(i-2) := mul_nonneg (by omega) (by omega)
      nlinarith only [hi,H]
  obtain ⟨ha,ha'⟩ := hsmall a (by linarith only [h₁,hz])
  obtain ⟨hb,hb'⟩ := hsmall b (by linarith only [h₂,hz])
  interval_cases a <;> interval_cases b
  all_goals try (norm_num at hz)
  all_goals try (norm_num at hu)
  all_goals norm_num [adjacent]

#print axioms site_adjacent_zero_of_sq_lt_two
end KiwiLean.R404.Triangular.FiniteHexChart
end
