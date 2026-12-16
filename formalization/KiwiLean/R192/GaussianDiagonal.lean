module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

/-! # Exact real anisotropic Gaussian integral in orthogonal coordinates -/

namespace KiwiLean.R192.GaussianDiagonal

open MeasureTheory
open scoped BigOperators
noncomputable section

theorem integral_weighted_squares {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∫ x : Fin n → ℝ, Real.exp (-(∑ i, a i * x i ^ 2))) =
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (∏ i, a i) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i (v : ℝ) => Real.exp (-a i * v ^ 2))]
  simp_rw [integral_gaussian, Real.sqrt_div Real.pi_pos.le]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hden : (∏ i, Real.sqrt (a i)) = Real.sqrt (∏ i, a i) := by
    rw [Real.sqrt_prod _ (fun i _ => (ha i).le)]
  have hnum : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [hden, hnum]

end
end KiwiLean.R192.GaussianDiagonal
