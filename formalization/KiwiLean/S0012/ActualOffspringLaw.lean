import KiwiLean.S0012.Moments
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The series estimates are expectations of the actual integer-valued
offspring random variable, not just of a formal sequence of weights. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.S0012

def offspring : Measure ℕ := offspringLaw.toMeasure

instance : IsProbabilityMeasure offspring := inferInstanceAs (IsProbabilityMeasure offspringLaw.toMeasure)

theorem degree_preserving : MeasurePreserving degree typeLaw.toMeasure offspring :=
  ⟨Measurable.of_discrete, PMF.toMeasure_map degree typeLaw Measurable.of_discrete⟩

theorem offspring_ge_two : ∀ᵐ k ∂offspring, 2 ≤ k := by
  rw [← degree_preserving.map_eq]
  exact (ae_map_iff Measurable.of_discrete.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
    (ae_of_all _ degree_ge_two)

theorem offspring_lintegral (f : ℕ → ℝ) :
    ∫⁻ k, ENNReal.ofReal (f k) ∂offspring =
      ∑' j, ENNReal.ofReal (prob j * f (degree j)) := by
  rw [← degree_preserving.lintegral_comp (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (f k))),
      lintegral_countable']
  apply tsum_congr; intro j
  rw [typeLaw.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  change ENNReal.ofReal (f (degree j)) * ENNReal.ofReal (prob j) = _
  rw [ENNReal.ofReal_mul (prob_pos j).le,mul_comm]

theorem offspring_mean : ∫⁻ k, (k:ℝ≥0∞) ∂offspring = 5/2 := by
  have he := offspring_lintegral (fun k : ℕ => (k:ℝ))
  simp only [ENNReal.ofReal_natCast] at he
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (prob_pos j).le (Nat.cast_nonneg _))
    mean_hasSum.summable,mean_hasSum.tsum_eq]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

theorem offspring_log_moment {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ k, ENNReal.ofReal ((k:ℝ) * (Real.log (1+(k:ℝ)))^s) ∂offspring) < ∞ := by
  rw [offspring_lintegral]
  simpa only [← mul_assoc] using (logMoment_summable hs).tsum_ofReal_ne_top.lt_top

theorem offspring_power_moment {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ k, ENNReal.ofReal ((k:ℝ)^(1+ε)) ∂offspring) = ∞ := by
  rw [offspring_lintegral]
  by_contra hn
  have hh := ENNReal.summable_toReal hn
  simp only [ENNReal.toReal_ofReal (mul_nonneg (prob_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))] at hh
  exact powerMoment_not_summable hε hh

#print axioms KiwiLean.S0012.offspring_mean
#print axioms KiwiLean.S0012.offspring_log_moment
#print axioms KiwiLean.S0012.offspring_power_moment
end KiwiLean.S0012
