module

public import KiwiLean.P5a.SimpleLower
public import KiwiLean.P5a.Transfer
public import KiwiLean.P5a.LogCube

/-! Probability and almost sure consequences of the unconditional estimates. -/
@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory Filter Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem SimpleWalk.probability_lower (h : SimpleWalk X μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ t : ℝ, 0 < t →
      μ.real {ω | (lis n (sample X ω):ℝ) < c * target n / t} ≤ 2/t := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨c,hc,hl⟩ := h.sharp_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [hl,eventually_gt_atTop 0] with n hl' hn
  intro t ht
  exact le_trans (measureReal_mono fun _ hω =>
    lt_of_lt_of_le hω (div_le_div_of_nonneg_right hl' ht.le)) (h.toIID.tight hn ht).2

theorem SimpleWalk.ae_lower (h : SimpleWalk X μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      c * target n / log (log n) ≤ (lis n (sample X ω):ℝ) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨c,hc,hl⟩ := h.sharp_lower
  refine ⟨c/400,by positivity,?_⟩
  filter_upwards [h.toIID.ae_mean_comparison] with ω hw
  filter_upwards [hw,hl,(tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0] with n hn hm ht
  rw [div_le_iff₀ (show 0 < log (log n) from ht)]
  linarith only [hn.1,hm]

theorem CenteredWalk.probability_upper (h : CenteredWalk X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t →
      μ.real {ω | t * (C * √n * (log n)^3) ≤ (lis n (sample X ω):ℝ)} ≤ 1/t := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨C,hC,hu⟩ := h.log_cube_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with n hu' hn
  intro t ht
  exact le_trans (measureReal_mono fun _ hω =>
    le_trans (mul_le_mul_of_nonneg_left hu' ht.le) hω) (h.toIID.tight hn ht).1

theorem CenteredWalk.ae_upper (h : CenteredWalk X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      (lis n (sample X ω):ℝ) ≤ C * √n * (log n)^3 * log (log n) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨C,hC,hu⟩ := h.log_cube_upper
  refine ⟨400*C,by positivity,?_⟩
  filter_upwards [h.toIID.ae_mean_comparison] with ω hw
  filter_upwards [hw,hu,(tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 0] with n hn hm ht
  have hl : 0 ≤ log (log n) := ht
  exact hn.2.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 400*log (log n))).trans_eq (by ring))

end KiwiLean.P5a
