import KiwiLean.R403Bochner
import KiwiLean.R403ContinuousKoopman
import KiwiLean.R403KoopmanPhase
import KiwiLean.R403SpectralRules

/-! Spectral cuts and normal phases on the actual continuous probability
action, with no supplied projection law or scalar spectral representation. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

local notation "H" => Lp ℂ 2 μ

theorem hull_spectrum (a : Action E μ)
    (ha : Continuous (fun z : E × X ↦ a.τ z.1 z.2)) :
    ∃ P : Set E → H →L[ℂ] H,
      Spectral P ∧ (∀ B, MeasurableSet B → IsStarProjection (P B)) ∧
        HasMoments P a.koopman := by
  obtain ⟨P,hP,hM⟩ :=
    joint_spectral a.koopman_zero_eq a.koopman_add_eq a.norm_koopman (a.continuous_koopman ha)
  exact ⟨P,hM.spectral hP,hP,hM⟩

#print axioms hull_spectrum

end KiwiLean.R403.Transfer.Action
