import KiwiLean.R192.StrictOppositeMoments

/-! # Transport actual R192 mixed expectations across an equal joint matrix law -/
namespace KiwiLean.R192.MixedMomentLawTransport
open MeasureTheory ProbabilityTheory
open R192.ResolventMonotonicity R192.OppositeMomentKernel R192.OppositeMomentTonelli
noncomputable section

variable {n : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {S T : Ω → Mat n} {S' T' : Ω' → Mat n}

theorem anchor_integral_eq_of_pairLaw
    (mS : Measurable S) (mT : Measurable T) (mS' : Measurable S') (mT' : Measurable T')
    (law : μ.map (fun w => (S w, T w)) = ν.map (fun w => (S' w, T' w)))
    (r : Fin n → ℝ) :
    (∫ w, anchorMixed (S w) (T w) r ∂μ) = ∫ w, anchorMixed (S' w) (T' w) r ∂ν := by
  let f (v : Mat n × Mat n) := anchorMixed v.1 v.2 r
  have m : Measurable f := measurable_anchorMixed measurable_fst measurable_snd r
  rw [← integral_map (mS.prodMk mT).aemeasurable m.aestronglyMeasurable,
    law, integral_map (mS'.prodMk mT').aemeasurable m.aestronglyMeasurable]

theorem mixedBound3_of_pairLaw
    (mS : Measurable S) (mT : Measurable T) (mS' : Measurable S') (mT' : Measurable T')
    (law : μ.map (fun w => (S w, T w)) = ν.map (fun w => (S' w, T' w)))
    {α : ℝ} (h : MixedBound3 α S T μ) :
    MixedBound3 α S' T' ν := by
  intro r hr
  rw [← anchor_integral_eq_of_pairLaw mS mT mS' mT' law r]
  exact h r hr

theorem strict_mixedBound3_of_pairLaw
    (mS : Measurable S) (mT : Measurable T) (mS' : Measurable S') (mT' : Measurable T')
    (law : μ.map (fun w => (S w, T w)) = ν.map (fun w => (S' w, T' w)))
    {α : ℝ} (i j : Fin n)
    (h : ∀ r : Fin n → ℝ, (∀ l, 0 < r l) → r i ≠ r j →
      splitMass α r < ∫ w, anchorMixed (S w) (T w) r ∂μ) :
    ∀ r : Fin n → ℝ, (∀ l, 0 < r l) → r i ≠ r j →
      splitMass α r < ∫ w, anchorMixed (S' w) (T' w) r ∂ν := by
  intro r hr hij
  rw [← anchor_integral_eq_of_pairLaw mS mT mS' mT' law r]
  exact h r hr hij

end
end KiwiLean.R192.MixedMomentLawTransport
