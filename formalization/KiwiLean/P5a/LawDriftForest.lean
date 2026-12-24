module

public import KiwiLean.P5a.LawDriftParameters
public import KiwiLean.P5a.AllocationScoreDefs

/-! # Root estimates for capped forest scores -/

@[expose] public section
namespace KiwiLean.P5a.Forest

open MeasureTheory Real Query

variable {B : ℝ} {a m : ℕ}

theorem integrable_capped_score (hB : 0 ≤ B) (a m : ℕ) :
    Integrable (capped B a) (forestLaw (treeLaw a) m).toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (a * B)
  refine ae_of_all _ (fun f => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ capped B a f by unfold capped; positivity)]
  exact min_le_left _ _

/-- A positive width permits selecting the full root level, up to the cap. -/
theorem expected_ge_roots (ha : 0 < a) (hm : m ≤ a * B) : (m : ℝ) ≤ expected B a m := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hm)
    (by positivity : 0 < (a : ℝ))
  let p := forestLaw (treeLaw a) m
  have hs : ∀ᵐ f ∂p.toMeasure, f ∈ p.support := by
    rw [ae_iff]
    apply (p.toMeasure_apply_eq_zero_iff (Set.to_countable _).measurableSet).mpr
    exact Set.disjoint_left.mpr fun _ hf hn => hn hf
  have h := integral_mono_ae (integrable_const (μ := p.toMeasure) (m : ℝ))
    (integrable_capped_score hB a m) (by
      filter_upwards [hs] with f hf
      apply le_min hm
      exact Nat.cast_le.mpr ((forestLaw_length hf).symm.le.trans (roots_le_score ha f)))
  simpa [expected, p] using h

theorem density_le_expected {n : ℕ} (h : Iteration.density n m ≤ B) :
    Iteration.density n m ≤ dyadicScore (expected B) n m := by
  have hm : (m : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) * B := by
    unfold Iteration.density at h
    rw [div_le_iff₀ (by positivity)] at h
    simpa [mul_comm] using h
  exact div_le_div_of_nonneg_right (expected_ge_roots (by positivity) hm) (by positivity)

end KiwiLean.P5a.Forest
