import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! An arbitrary real test of an exactly finite-valued random measure is
measurable for its pushforward law, even if the test is not continuous
on all finite measures. Used for the literal mass of an observation set. -/
noncomputable section
namespace KiwiLean.R404.GPSBump
open MeasureTheory Set Filter
theorem finite_law_test {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {μ:Measure A} {f:A→B} (fm:Measurable f) {S:Set B} (sf:S.Finite) (hs:∀a,f a∈ S) (g:B→ℝ) :
    AEStronglyMeasurable g (μ.map f) := by
  classical
  have sm : Measurable (S.indicator g) := measurable_zero.measurable_of_countable_ne
    (sf.countable.mono (by intro x h; by_contra off; exact h (by simp [off])))
  have full : ∀ᵐ x ∂μ.map f, x∈S := (ae_map_iff fm.aemeasurable sf.measurableSet).mpr
    (Eventually.of_forall hs)
  exact (sm.aemeasurable.congr (full.mono (fun x hx=>indicator_of_mem hx g))).aestronglyMeasurable
#print axioms finite_law_test
end KiwiLean.R404.GPSBump
