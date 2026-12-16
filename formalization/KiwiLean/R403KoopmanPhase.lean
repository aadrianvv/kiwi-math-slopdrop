import KiwiLean.R403NormalProjection
import KiwiLean.R403Koopman

/-! Spectral normal levels for the actual hull action admit a measurable phase
multiplier, and its product with its adjoint is the corresponding cutoff. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KiwiLean.R403.NormalPhase

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] {μ : Measure X}

local notation "H" => Lp ℂ 2 μ

theorem phase_of_action
    (a : Transfer.Action E μ) {P : Set E → H →L[ℂ] H}
    (spectral : Spectral P) (self : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (moments : HasMoments P a.koopman) (η : E) (freq : ℝ)
    [SeparableSpace ((P {θ | inner ℝ θ η = freq}).range)] :
    ∃ (_ : CompleteSpace (P {θ | inner ℝ θ η = 0}).range),
    ∃ (u : X → ℂ) (U : (P {θ | inner ℝ θ η = 0}).range →L[ℂ] H),
      Measurable u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      (∀ h : ℝ, ∀ᵐ x ∂μ, u (a.τ (h • η) x) = normalCharacter freq h * u x) ∧
      (∀ f, ∀ᵐ x ∂μ, U f x = u x * (f : H) x) ∧
      U ∘L U.adjoint = P {θ | inner ℝ θ η = freq} :=
  phase_of_koopman_spectral_levels spectral self moments a.koopman_zero_eq a.norm_koopman η freq
    (fun h => a.τ (h • η)) (fun h => (a.preserving (h • η)).quasiMeasurePreserving)
    (fun h => a.coe_koopman (h • η))

#print axioms phase_of_action

end KiwiLean.R403.NormalPhase
