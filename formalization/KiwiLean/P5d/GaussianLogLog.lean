import KiwiLean.P5d.CanonicalApproximation
import KiwiLean.P5d.GaussianMean
import KiwiLean.P5d.LogLogTransfer

/-! No strong approximation hypothesis: on Gaussian increments the
finite packet estimates suffice, for both means and both sample scores. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {d : ℕ} {X : Ω → ℕ → VectorD d} {S : Matrix (Fin d) (Fin d) ℝ}

theorem WalkIID.gaussian_loglog (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef)
    (hG : HasLaw (fun ω ↦ X ω 0) (stepLaw S : Measure (VectorD d)) (P : Measure Ω)) :
    LogLogBound (expectedStrict P X) (exponent S) (64 + exponent S * log 2) ∧
    LogLogBound (expectedWeak P X) (exponent S) (64 + exponent S * log 2) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      LogLogBound (fun n ↦ (strictLis n (X ω):ℝ)) (exponent S) (68 + exponent S * log 2) ∧
      LogLogBound (fun n ↦ (weakLis n (X ω):ℝ)) (exponent S) (68 + exponent S * log 2) := by
  rw [show (64:ℝ) = 2*32 by norm_num,show (68:ℝ) = 2*(32+2) by norm_num]
  apply h.loglog_transfer_bound (gamma_nonneg (wiener S)) (by norm_num : (0:ℝ) ≤ 32)
    (by norm_num : (0:ℝ) ≤ 32)
  · apply dyadicLogBound_of_logb
    filter_upwards [finite_gaussian_approximation hd hs] with m hm
    have hh : expectedStrict P X (2^m) = finiteGaussian S strictLis (2^m) :=
      h.gaussian_mean hG (strict_wordScore d) (2^m)
    rw [hh]
    exact hm.2.1
  · apply dyadicLogBound_of_logb
    filter_upwards [finite_gaussian_approximation hd hs] with m hm
    have hh : expectedWeak P X (2^m) = finiteGaussian S weakLis (2^m) :=
      h.gaussian_mean hG (weak_wordScore d) (2^m)
    rw [hh]
    exact hm.2.2

#print axioms WalkIID.gaussian_loglog
end
end KiwiLean.P5d
