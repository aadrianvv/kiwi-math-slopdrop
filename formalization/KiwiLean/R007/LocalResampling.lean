import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! A true section estimate for an event on independent local and outside noise.
A block may be resampled on any fixed positive-probability ``good'' set.
This converts a polynomial soft-wall estimate into domination of the marginal
under the rare conditioning event, without taking any pointwise disintegration. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory Set Real
open scoped ENNReal
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem resampled_section_bound {A : Set (X × Y)} {G : Set X}
    {B : X → Set (X × Y)} {M : X → ℝ} (g : 0<μ.real G)
    (replace : ∀ x x' y, (x,y)∈A → x'∈G → (x',y)∈B x)
    (price : ∀ x, (μ.prod ν).real (B x) ≤ M x * (μ.prod ν).real A)
    (x : X) : ν.real (Prod.mk x ⁻¹' A) ≤ (M x / μ.real G)*(μ.prod ν).real A := by
  have sub : G ×ˢ (Prod.mk x ⁻¹' A) ⊆ B x := by
    rintro ⟨x',y⟩ h
    exact replace _ _ _ h.2 h.1
  have L := (measureReal_mono sub (measure_ne_top (μ.prod ν) _)).trans (price x)
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul] at L
  change μ.real G * ν.real (Prod.mk x ⁻¹' A) ≤ _ at L
  calc
    _ ≤ (M x * (μ.prod ν).real A) / μ.real G := (le_div_iff₀ g).mpr (by simpa only [mul_comm] using L)
    _ = _ := by ring

/-- The conditioned local sheet is dominated by the unconditioned local law
weighted by the explicit section bound, on every measurable test set. -/
theorem resampled_local_bound {A : Set (X × Y)} (hA : MeasurableSet A)
    {w : X → ℝ≥0∞}
    (bound : ∀ x, ν (Prod.mk x ⁻¹' A) ≤ w x * (μ.prod ν) A)
    (S : Set X) (hS : MeasurableSet S) :
    (μ.prod ν) (((Prod.fst : X × Y → X) ⁻¹' S) ∩ A) ≤
      (∫⁻ x in S, w x ∂μ) * (μ.prod ν) A := by
  rw [Measure.prod_apply ((measurable_fst hS).inter hA),← lintegral_indicator hS]
  calc
    _ ≤ ∫⁻ x, (S.indicator w x) * (μ.prod ν) A ∂μ := by
      apply lintegral_mono
      intro x
      by_cases z : x∈S
      · have E : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ A) = Prod.mk x ⁻¹' A := by
          ext y;change ((x∈S) ∧ (x,y)∈A) ↔ _;simp [z]
        simpa only [E,indicator_of_mem z] using bound x
      · have E : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S ∩ A) = ∅ := by
          ext y;change ((x∈S) ∧ (x,y)∈A) ↔ False;simp [z]
        simp [E,z]
    _ = _ := lintegral_mul_const' _ _ (measure_ne_top _ _)

#print axioms resampled_section_bound
#print axioms resampled_local_bound
end KiwiLean.R007.Gaussian
