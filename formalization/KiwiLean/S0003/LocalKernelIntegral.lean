import KiwiLean.S0003.DyadicLocalKernel
import KiwiLean.S0003.DyadicKernelSeries

/-! Explicit local inverse-power integral bound, with only polynomial
small-ball growth and positive exponent gap. The center is punctured;
the ENNReal extension of the reciprocal is zero there for positive
powers, so the estimate also handles measures charging the center. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem localKernelIntegral_explicit (μ : Measure X) (x : X) (R C : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (p k : ℕ) (hk : 0 < k)
    (growth : ∀ r : ℝ, 0 < r → r ≤ R →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^(p+k))) :
    ∫⁻ z in {z | 0 < dist z x ∧ dist z x ≤ R},
      ENNReal.ofReal (1/(dist z x)^p) ∂μ ≤
      ENNReal.ofReal (C*2^p*R^k/(1-((1:ℝ)/2)^k)) := by
  have h := dyadic_singular_lintegral μ x R C hR hC (p+k) p growth
  rw [dyadic_series_sum p k hk R C hR hC] at h
  exact h

#print axioms localKernelIntegral_explicit
end
end KiwiLean.S0003
