module

public import KiwiLean.P5a.FineSharp
public import KiwiLean.P5a.PathBounds

/-! # Sharp mean and almost sure log exponent of the fair walk

The upper estimates in probability and almost surely are universal for
nondegenerate centered square-integrable increments. For the fair walk
the matching lower bound also gives the limiting log exponent. -/

@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory Real Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem CenteredWalk.sharp_probability_upper (h : CenteredWalk X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t →
      μ.real {ω | t * (C * target n) ≤ (lis n (sample X ω):ℝ)} ≤ 1/t := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨C,hC,hu⟩ := h.sharp_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with n hu' hn
  intro t ht
  exact le_trans (measureReal_mono fun _ hω =>
    le_trans (mul_le_mul_of_nonneg_left hu' ht.le) hω) (h.toIID.tight hn ht).1

theorem CenteredWalk.sharp_ae_upper (h : CenteredWalk X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      (lis n (sample X ω):ℝ) ≤ C * target n * log (log n) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨C,hC,hu⟩ := h.sharp_upper
  refine ⟨400*C,by positivity,?_⟩
  filter_upwards [h.toIID.ae_mean_comparison] with ω hw
  filter_upwards [hw,hu,(tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 0] with n hn hm ht
  have hl : 0 ≤ log (log n) := ht
  exact hn.2.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 400*log (log n))).trans_eq (by ring))

theorem SimpleWalk.as_centered (h : SimpleWalk X μ) : CenteredWalk X μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  refine ⟨h.toIID,MemLp.of_bound (h.meas 0).aestronglyMeasurable 1 ?_,?_,?_⟩
  · filter_upwards [h.ae_sign] with ω hω
    rcases hω with he | he <;> simp [he]
  · have hh : (∫ ω, X 0 ω ∂μ) = ∫ ω, -(X 0 ω) ∂μ := h.symmetric.integral_eq
    rw [integral_neg] at hh
    linarith
  · have hh : (∫ ω, X 0 ω ^ 2 ∂μ) = ∫ _ : Ω, (1:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.ae_sign] with ω hω
      rcases hω with he | he <;> norm_num [he]
    rw [hh]
    simp

theorem SimpleWalk.sharp_order (h : SimpleWalk X μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * target n ≤ meanLis X μ n ∧ meanLis X μ n ≤ C * target n := by
  obtain ⟨c,hc,hl⟩ := h.sharp_lower
  obtain ⟨C,hC,hu⟩ := h.as_centered.sharp_upper
  exact ⟨c,C,hc,hC,hl.and hu⟩

theorem SimpleWalk.mean_log_power (h : SimpleWalk X μ) :
    Tendsto (fun n : ℕ => log (meanLis X μ n / √n) / log (log n)) atTop (𝓝 (3/2:ℝ)) :=
  (logPower_of_sharp_order (M := meanLis X μ) (θ := 3/2) h.sharp_order).2

theorem SimpleWalk.ae_log_power (h : SimpleWalk X μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      log ((lis n (sample X ω):ℝ) / √n) / log (log n)) atTop (𝓝 (3/2:ℝ)) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  exact h.toIID.ae_log_power h.mean_log_power

end KiwiLean.P5a
