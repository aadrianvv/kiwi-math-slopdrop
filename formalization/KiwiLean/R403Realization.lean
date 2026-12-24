import KiwiLean.R403OrbitCompression

/-!
# R403: interface of the stationary realization

The action is on a compact metric probability space. Multiplication and
translation are literal pointwise operations on L² representatives.
The comparison is only asserted off a null set of ambient parameters.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

structure Action.Realization {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (a : Action E μ) (k : Kernel E X) (K : Set E) (ρ : Measure E)
    (B M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (γ : ℝ) : Prop where
  continuous_action : Continuous (fun z : E × X ↦ a.τ z.1 z.2)
  continuous_kernel : Continuous (Function.uncurry k.k)
  multiplier : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω
  spectral : Spectral P
  projections : ∀ U, MeasurableSet U → IsStarProjection (P U)
  moments : HasMoments P a.koopman
  atom : ∃ v, v ≠ 0 ∧ P {0} v = v
  formula : StationaryFormula ρ M B a.koopman
  continuous : Continuous M
  projection : ∀ t, IsStarProjection (M t)
  nonneg : 0 ≤ γ
  strict : γ < 1
  comparison : ∀ᵐ t ∂volume, ‖P (cutoff K t) - M t‖ ≤ γ

def HasStationaryAction (K : Set E) : Prop :=
  ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
    (ρ : Measure E) (_ : ρ.IsAddHaarMeasure) (a : Action E μ) (k : Kernel E X)
    (B M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (γ : ℝ), a.Realization k K ρ B M P γ

end KiwiLean.R403.Transfer
