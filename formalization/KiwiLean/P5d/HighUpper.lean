import KiwiLean.P5d.HighGaussianTail
import KiwiLean.P5d.HighRecurrence
import KiwiLean.P5d.HighIteration
import KiwiLean.P5d.CanonicalExponent

/-! Upper exponent at identity covariance. We perform all dimension
dependent estimates on one Gaussian stream. Fixed-covariance transfer
removes any coordinate-independence condition from the conclusion. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Matrix Filter Real
noncomputable section

theorem identity_upper {d A B L D p : ℕ} {a β : ℝ}
    (hd : 2 ≤ d) (hp : 0 < p) (hD : 1 < D) (hB : B = A*D)
    (hA : d*(2*L+1) ≤ A) (hL : (24*d^4)^2 ≤ L)
    (ha : 0 ≤ a) (hβ : 3 ≤ (2:ℝ)^d * β)
    (hbad : B*(4*(d:ℝ)*exp (1/2-(d:ℝ)^3)) + ((B:ℝ)^2*β)^d ≤ a^2)
    (hsmall : 7*a*(24*(p:ℝ)*B)^p ≤ B)
    (hgood : (2:ℝ)^p*(B:ℝ)^4*β ≤ 1/2) :
    exponent (identityMatrix d) ≤ logb 2 (3*(B:ℝ)) / ((p:ℝ)*logb 2 D) := by
  have hs : (identityMatrix d).PosDef := PosDef.one
  have h := stream_iid (identityMatrix d)
  have hl := (h.common_exponent hd hs (stream_covariance hs.posSemidef)).2.1
  have hA' : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hB' : 0 < B := by rw [hB]; positivity
  have hβ' : 0 ≤ β := (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^d)).mp
    (by rw [mul_zero]; exact le_trans (by norm_num) hβ)
  refine moment_rate (X := streamSteps) (μ := law d) h.measurable hp hD hB hA' hl ?_
  intro M hM
  have hc (n : ℕ) (hn : L*M ≤ n) :
      (law d).real (streamSteps ⁻¹' crosses n (cap d M)) ≤ β :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^d)).mp
      ((reference_crosses hd hM hL hn).trans hβ)
  exact recurrence h hp hB' hM hA hA' ha hβ' (reference_excursion hd hM)
    hc hbad hsmall hgood (mean_pow_le h.measurable hp _)

#print axioms identity_upper
end
end KiwiLean.P5d.High
