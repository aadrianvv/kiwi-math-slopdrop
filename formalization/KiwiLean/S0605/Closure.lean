module

public import KiwiLean.S0605.Large

@[expose] public section

namespace KiwiLean.S0605

open MeasureTheory Filter
open scoped Topology

noncomputable section

theorem jointProcess_simple (φ : Phase) :
    Function.Injective (fun p => phasePoint φ + scaledPoint p) := by
  exact normalizedPoint_injective (phasePoint φ)

theorem s0605_ranked_closure :
    (∀ t : RealPoint, MeasurePreserving (phaseShift t) phaseMeasure phaseMeasure) ∧
    (∀ t : RealPoint, ∀ φ : Phase,
      JointProcess (phaseShift t φ) = translateProcess t (JointProcess φ)) ∧
    (∀ {s : Set Phase}, MeasurableSet s →
      (∀ t : RealPoint, phaseShift t ⁻¹' s =ᵐ[phaseMeasure] s) →
      s =ᵐ[phaseMeasure] (∅ : Set Phase) ∨ s =ᵐ[phaseMeasure] (Set.univ : Set Phase)) ∧
    (∀ φ : Phase, Disjoint (JointProcess φ).1 (JointProcess φ).2) ∧
    (∀ φ : Phase, NormalizedIntensityOneAt (phasePoint φ) (JointProcess φ).1 ∧
      NormalizedIntensityOneAt (phasePoint φ) (JointProcess φ).2) ∧
    (∀ φ : Phase,
      Tendsto (largeRegionDensity (JointProcess φ).1 (phasePoint φ)) atTop (𝓝 1) ∧
      Tendsto (largeRegionDensity (JointProcess φ).2 (phasePoint φ)) atTop (𝓝 1)) ∧
    (∀ φ : Phase, Function.Injective (fun p => phasePoint φ + scaledPoint p)) ∧
    (∀ φ : Phase, ∀ m : RealPoint → RealPoint,
      PlanarRedMatching (JointProcess φ).1 (JointProcess φ).2 m → False) := by
  refine ⟨measurePreserving_phaseShift, jointProcess_shift, ?_, jointProcess_disjoint,
    jointProcess_intensity_one, jointProcess_largeRegion_intensity, jointProcess_simple,
    no_planarRedMatching_jointProcess⟩
  intro s hs hinv
  exact jointProcess_ergodic_event hs hinv

end

end KiwiLean.S0605
