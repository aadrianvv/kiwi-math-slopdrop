import Mathlib.MeasureTheory.Measure.Real
/-! Restricting to an arbitrary mark never increases an additive nested-event gap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory
theorem marked_set_gap {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A B M : Set X} (ab : A ⊆ B) (ma : MeasurableSet A) (mm : MeasurableSet M) :
    μ.real (M ∩ B) - μ.real (M ∩ A) ≤ μ.real B - μ.real A := by
  rw [←measureReal_sdiff (inter_subset_inter_right M ab) (mm.inter ma),←measureReal_sdiff ab ma]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro x ⟨h,h'⟩
  exact ⟨h.2,fun hx => h' ⟨h.1,hx⟩⟩

#print axioms marked_set_gap
end KiwiLean.R007.Gaussian
