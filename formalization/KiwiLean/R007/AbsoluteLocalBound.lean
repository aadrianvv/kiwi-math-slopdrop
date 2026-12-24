import KiwiLean.R007.LocalResampling
/-! An arbitrary external finite mass can normalize a joint unconditioned
domination, including when that mass vanishes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory Set Real
open scoped ENNReal
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem absolute_local_bound {A : Set (X × Y)} (hA : MeasurableSet A)
    {c:ℝ≥0∞} (hc:c≠⊤) {w : X → ℝ≥0∞}
    (bound : ∀ x, ν (Prod.mk x ⁻¹' A) ≤ w x * c)
    (S : Set X) (hS : MeasurableSet S) :
    (μ.prod ν) (((Prod.fst : X × Y → X) ⁻¹' S) ∩ A) ≤
      (∫⁻ x in S, w x ∂μ) * c := by
  rw [Measure.prod_apply ((measurable_fst hS).inter hA),← lintegral_indicator hS]
  calc
    _ ≤ ∫⁻ x, (S.indicator w x) * c ∂μ := by
      apply lintegral_mono
      intro x
      by_cases z : x∈S
      · have E : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ A) = Prod.mk x ⁻¹' A := by
          ext y;change ((x∈S) ∧ (x,y)∈A) ↔ _;simp [z]
        simpa only [E,indicator_of_mem z] using bound x
      · have E : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ A) = ∅ := by
          ext y;change ((x∈S) ∧ (x,y)∈A) ↔ False;simp [z]
        simp [E,z]
    _ = _ := lintegral_mul_const' _ _ hc

#print axioms absolute_local_bound
end KiwiLean.R007.Gaussian
