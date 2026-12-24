import KiwiLean.R192.UniformDirectionIntegrals
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Positive weighted atoms from finite-range Borel quantization -/
namespace KiwiLean.R192.FiniteDirectionMeasure
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

theorem finite_pushforward_atoms (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → X} (hf : Measurable f) (hfin : (Set.range f).Finite) :
    ∃ s : Finset X, (∀ a ∈ s, a ∈ Set.range f ∧
      0 < (μ.map f) {a} ∧ (μ.map f) {a} < ∞) ∧
      μ.map f = ∑ a ∈ s, (μ.map f) {a} • Measure.dirac a := by
  classical
  let ν := μ.map f
  let s₀ := hfin.toFinset
  let s := s₀.filter (fun a => ν {a} ≠ 0)
  have hsum : ν = ∑ a ∈ s₀, ν {a} • Measure.dirac a := by
    have hmem : ∀ᵐ x ∂μ, f x ∈ s₀ :=
      ae_of_all μ (fun x => hfin.mem_toFinset.mpr (mem_range_self x))
    simpa only [ν, Measure.map_apply hf (measurableSet_singleton _)] using
      (Measure.ae_mem_finset_iff_map_eq_sum_dirac hf.aemeasurable).mp hmem
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ f
  refine ⟨s, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha₀, haz⟩ := Finset.mem_filter.mp ha
    exact ⟨hfin.mem_toFinset.mp ha₀, pos_iff_ne_zero.mpr haz, measure_lt_top _ _⟩
  · change ν = ∑ a ∈ s, ν {a} • Measure.dirac a
    refine hsum.trans ?_
    change (∑ a ∈ s₀, ν {a} • Measure.dirac a) =
      ∑ a ∈ s₀.filter (fun a => ν {a} ≠ 0), ν {a} • Measure.dirac a
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases haz : ν {a} = 0 <;> simp [haz]

end
end KiwiLean.R192.FiniteDirectionMeasure
