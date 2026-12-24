import Mathlib

/-! A decaying upper bound on the raw stopping event gives both
almost sure finiteness and the real-duration tail used in truncation.
The finiteness conclusion does not use any assumption on toReal at ∞. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem survival_adapter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {τ : Ω → ℝ≥0∞} {C : ℝ}
    (hs : ∀ t : ℝ≥0, 0 < t →
      μ.real {x | (t:ℝ≥0∞) < τ x} ≤ C / (t:ℝ)^(1/3:ℝ)) :
    (∀ᵐ x ∂μ, τ x ≠ ∞) ∧
      (∀ u : ℝ, 1 ≤ u → μ.real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ)) := by
  constructor
  · let E := {x | τ x = ∞}
    have he : μ.real E ≤ 0 := by
      by_contra! h
      obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (C/μ.real E))
      have hm' : (0:ℝ) < m := zero_lt_one.trans ((le_max_left _ _).trans_lt hm)
      have hm₀ : 0 < m := Nat.cast_pos.mp hm'
      have ht := hs ((m:ℝ≥0)^3) (by positivity)
      rw [NNReal.coe_pow,NNReal.coe_natCast,← Real.rpow_natCast_mul (Nat.cast_nonneg m)] at ht
      norm_num at ht
      have hh : μ.real E ≤ C / m := by
        refine (measureReal_mono ?_).trans ht
        intro x hx
        change (((m:ℝ≥0)^3):ℝ≥0∞) < τ x
        rw [show τ x = ∞ from hx]
        exact ENNReal.coe_lt_top
      have hc := (div_lt_iff₀ h).mp ((le_max_right _ _).trans_lt hm)
      linarith only [hc,(le_div_iff₀ hm').mp hh]
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp (le_antisymm he measureReal_nonneg)
  · intro u hu
    let t : ℝ≥0 := ⟨u,by linarith⟩
    refine (measureReal_mono ?_).trans (hs t (show 0 < u by linarith))
    intro x hx
    change (t:ℝ≥0∞) < τ x
    by_contra! hle
    exact (show u < (τ x).toReal from hx).not_ge (ENNReal.toReal_mono ENNReal.coe_ne_top hle)

#print axioms survival_adapter
end
end KiwiLean.P5e.Bonus
