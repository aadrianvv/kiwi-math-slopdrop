import KiwiLean.P5d.CanonicalExponent
import KiwiLean.P5d.GaussianApproximation

/-! The exponent can be approximated using finite Gaussian integrals
alone. Both orders and the closed-cell optimum share a single error
bound, with the onset allowed to depend on the covariance. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}

theorem finite_gaussian_approximation (hd : 2 ≤ d) (hs : S.PosDef) :
    ∀ᶠ k : ℕ in atTop,
      |logb 2 (a (wiener S) k) / k - exponent S| ≤ 32*logb 2 k / k ∧
      |logb 2 (finiteGaussian S strictLis (2^k)) / k - exponent S| ≤ 32*logb 2 k / k ∧
      |logb 2 (finiteGaussian S weakLis (2^k)) / k - exponent S| ≤ 32*logb 2 k / k := by
  have hf := (stream_iid S).full_of_posDef hs (stream_covariance hs.posSemidef)
  exact finite_estimates_of_gain ((stream_iid S).grid_gain (wiener_spec S) hf hd)

#print axioms finite_gaussian_approximation
end
end KiwiLean.P5d
