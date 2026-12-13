module
public import KiwiLean.P5a.AlmostSure
public import KiwiLean.P5a.GeometricAE
public import KiwiLean.P5a.LogPower

/-! Almost sure transfer for the log exponent. The law need not be centered
or have moments. Even the existence of a mean exponent is only used at
the last step. -/
@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory Real Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {θ : ℝ}

/-- All iid walks track the mean to within one iterated logarithm on
almost every sample path, eventually at every horizon. -/
theorem IID.ae_mean_comparison (h : IID X μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      let L := (lis n (sample X ω) : ℝ)
      let M := meanLis X μ n
      M ≤ 400 * log (log n) * L ∧ L ≤ 400 * log (log n) * M := by
  apply h.ae_of_dyadic
  exact ae_dyadic_geometric (μ := μ) (fun m ω => (lis (2^m) (sample X ω):ℝ))
    (fun m => meanLis X μ (2^m)) (fun _ j _ => h.mean_upper_tail (by positivity) j)
    (fun _ _ hj hn => h.mean_lower_tail hj hn)

theorem IID.ae_log_power (h : IID X μ)
    (hlim : Tendsto (fun n : ℕ => log (meanLis X μ n / √n) / log (log n)) atTop (𝓝 θ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      log ((lis n (sample X ω):ℝ) / √n) / log (log n)) atTop (𝓝 θ) := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < meanLis X μ n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using zero_lt_one.trans_le (h.one_le_mean hn)
  exact h.ae_mean_comparison.mono fun ω he =>
    logPower_of_mean_limit_const (L := fun n => (lis n (sample X ω):ℝ)) (K := 400)
      (by positivity) he hp hlim

theorem IID.ae_of_sharp_mean (h : IID X μ)
    (ho : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (√n * (log n)^θ) ≤ meanLis X μ n ∧ meanLis X μ n ≤ C * (√n * (log n)^θ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      log ((lis n (sample X ω):ℝ) / √n) / log (log n)) atTop (𝓝 θ) :=
  h.ae_log_power (logPower_of_sharp_order ho).2

end KiwiLean.P5a
