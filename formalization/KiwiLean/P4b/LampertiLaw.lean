import KiwiLean.P4b.PersistenceRate
import KiwiLean.P4b.LampertiCovariance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance

/-! Exact stationary input interface. Different Hurst indices need not
be coupled on one probability space. -/
namespace KiwiLean.P4b
open MeasureTheory ProbabilityTheory Set
noncomputable section

universe u

structure LampertiLaw (h : ℝ) where
  Ω : Type u
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  X : ℝ → Ω → ℝ
  measurable : ∀ t, Measurable (X t)
  paths : ∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω)
  gaussian : IsGaussianProcess X μ
  centered : ∀ t, ∫ ω, X t ω ∂μ = 0
  covariance : ∀ t s, cov[X t, X s; μ] = R h |t-s|

attribute [instance] LampertiLaw.space LampertiLaw.prob

def LampertiLaw.samples {h : ℝ} (L : LampertiLaw h) (ω : L.Ω) (t : ℝ) : ℝ := L.X t ω

/-- Eventual positivity of the probabilities and convergence of the
actual normalized log survival, not a surrogate rate. -/
def StationaryRates (θ : ℝ → ℝ) : Prop :=
  ∀ h ∈ Ioo (0:ℝ) 1, ∃ L : LampertiLaw.{u} h, HasRate L.samples L.μ (θ h)

end
end KiwiLean.P4b
