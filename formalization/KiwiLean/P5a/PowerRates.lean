module

public import KiwiLean.P5a.Transfer

/-! # Mean-power orders and their sample consequences

The two tail estimates give tightness both for the normalized length
and for its reciprocal. The constants are independent of the requested
tail level and the almost-sure limit holds along all horizons. -/

@[expose] public section
namespace KiwiLean.P5a
open MeasureTheory Filter Real Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {θ : ℝ}

def PowerRates (X : ℕ → Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c * √n * (log n)^θ ≤ meanLis X μ n ∧ meanLis X μ n ≤ C * √n * (log n)^θ ∧
    ∀ t : ℝ, 0 < t →
      μ.real {ω | t * (C * √n * (log n)^θ) ≤ (lis n (sample X ω):ℝ)} ≤ 1/t ∧
      μ.real {ω | (lis n (sample X ω):ℝ) < c * √n * (log n)^θ / t} ≤ 2/t) ∧
  Tendsto (fun n : ℕ => log (meanLis X μ n / √n) / log (log n)) atTop (𝓝 θ) ∧
  ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
    log ((lis n (sample X ω):ℝ) / √n) / log (log n)) atTop (𝓝 θ)

theorem IID.tails_of_power_order (h : IID X μ)
    (ho : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * √n * (log n)^θ ≤ meanLis X μ n ∧ meanLis X μ n ≤ C * √n * (log n)^θ) :
    PowerRates X μ θ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  obtain ⟨c,C,hc,hC,hb⟩ := ho
  have hl := (logPower_of_sharp_order (M := meanLis X μ) (θ := θ)
    ⟨c,C,hc,hC,by simpa only [mul_assoc] using hb⟩).2
  refine ⟨⟨c,C,hc,hC,?_⟩,hl,h.ae_log_power hl⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n he hn
  refine ⟨he.1,he.2,fun t ht => ?_⟩
  obtain ⟨hu,hd⟩ := h.tight hn ht
  exact ⟨le_trans (measureReal_mono fun _ hw =>
    le_trans (mul_le_mul_of_nonneg_left he.2 ht.le) hw) hu,
    le_trans (measureReal_mono fun _ hw =>
      lt_of_lt_of_le hw (div_le_div_of_nonneg_right he.1 ht.le)) hd⟩

end KiwiLean.P5a
