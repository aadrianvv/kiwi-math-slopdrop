import KiwiLean.R400.FixedComparisonGCoefficients

/-!
# Genuine quantitative positivity of comparison G on |z|≤1.30

The analytic Taylor series of the *actual* complex G is compared
term by term to its value at 1.30. The nonconstant coefficients
are nonpositive reals by the checked ODE recurrence. The lower
bound at the real point is exact, hence so is the disk bound.
-/

namespace KiwiLean.R400.FixedComparisonGPositive

open Set Metric Complex
open scoped Topology
open FixedUnivalentResidues FixedComparisonGAnalytic FixedComparisonGCoefficients
noncomputable section

def taylorTerm (z : ℂ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * (z^n * iteratedDeriv n comparisonG 0)

theorem taylorTerm_hasSum {z : ℂ} (inside : ‖z‖ < Real.pi/2) :
    HasSum (taylorTerm z) (comparisonG z) := by
  have bz : z ∈ ball (0:ℂ) (Real.pi/2) := by simpa only [mem_ball, dist_zero_right] using inside
  change HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ * (z^n*iteratedDeriv n comparisonG 0))
    (comparisonG z)
  simpa only [sub_zero, smul_eq_mul] using Complex.hasSum_taylorSeries_on_ball diff_on_disk bz

private theorem taylorTerm_radial {r : ℝ} {z : ℂ} (inside : ‖z‖ ≤ r) (n : ℕ) :
    (taylorTerm (r:ℂ) n).re ≤ (taylorTerm z n).re := by
  by_cases n0 : n = 0
  · subst n
    simp [taylorTerm]
  have np : 0 < n := Nat.pos_of_ne_zero n0
  obtain ⟨c, c0, real⟩ := comparisonG_derivative_nonpositive_real np
  have coeff (w : ℂ) : taylorTerm w n = (((n.factorial:ℝ)⁻¹*c : ℝ):ℂ) * w^n := by
    rw [taylorTerm, real]
    push_cast
    ring
  have ζ : (z^n).re ≤ r^n := (Complex.re_le_norm _).trans (by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) inside n)
  rw [coeff, coeff, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, zero_mul, sub_zero, sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact mul_le_mul_of_nonpos_left ζ (mul_nonpos_of_nonneg_of_nonpos (by positivity) c0)

theorem comparisonG_re_ge_radius {r : ℝ} (rNonnegative : 0 ≤ r)
    (rInside : r < Real.pi/2) {z : ℂ} (inside : ‖z‖ ≤ r) :
    (comparisonG (r:ℂ)).re ≤ (comparisonG z).re := by
  have rNorm : ‖(r:ℂ)‖ = r := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg rNonnegative]
  have radSum : HasSum (fun n => (taylorTerm (r:ℂ) n).re) (comparisonG (r:ℂ)).re :=
    Complex.reCLM.hasSum (taylorTerm_hasSum (rNorm.trans_lt rInside))
  have zSum : HasSum (fun n => (taylorTerm z n).re) (comparisonG z).re :=
    Complex.reCLM.hasSum (taylorTerm_hasSum (inside.trans_lt rInside))
  rw [← radSum.tsum_eq, ← zSum.tsum_eq]
  exact Summable.tsum_le_tsum (taylorTerm_radial inside) radSum.summable zSum.summable

/-- The source's exact quantitative comparison on the whole disk,
including |z|=1.30. -/
theorem comparisonG_re_gt_one_fifth {z : ℂ} (inside : ‖z‖ ≤ 13/10) :
    1/5 < (comparisonG z).re :=
  comparisonG_real_endpoint_gt.trans_le
    (comparisonG_re_ge_radius (by norm_num) (by linarith [Real.pi_gt_three]) inside)

end
end KiwiLean.R400.FixedComparisonGPositive
