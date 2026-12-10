module

public import KiwiLean.Wave36_4Support.Wave36_4Truncation
public import KiwiLean.Wave36_4Support.Wave36_4Survival
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open scoped Topology
open Filter MeasureTheory Set
namespace KiwiLean.Wave36_4

def clip (k : ℕ) (x : ℝ) : ℝ := min x k

theorem clip_measurable (k : ℕ) : Measurable (clip k) :=
  (continuous_id.min continuous_const).measurable

theorem clip_of_nonnegative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (hn : 0 ≤ᵐ[μ] X)
    (k : ℕ) : Integrable (fun ω => clip k (X ω)) μ := by
  apply (integrable_const (k:ℝ)).mono'
    ((clip_measurable k).comp_aemeasurable hX).aestronglyMeasurable
  filter_upwards [hn] with ω hw
  change ‖min (X ω) (k:ℝ)‖ ≤ (k:ℝ)
  rw [Real.norm_of_nonneg (le_min hw (by positivity))]
  exact min_le_right _ _

theorem integral_of_clip_converges {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (k : ℕ) :
    Tendsto (fun n => ∫ ω, clip k (X n ω) ∂μ) atTop (𝓝 (∫ ω, clip k (Y ω) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (k:ℝ))
  · exact fun n => ((clip_measurable k).comp_aemeasurable (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hn n] with ω hw
    change ‖min (X n ω) (k:ℝ)‖ ≤ (k:ℝ)
    rw [Real.norm_of_nonneg (le_min hw (by positivity))]
    exact min_le_right _ _
  · filter_upwards [h] with ω hω
    exact hω.min (tendsto_const_nhds (x := (k:ℝ)))

theorem integral_clips_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) (hN : 0 ≤ᵐ[μ] X) :
    Tendsto (fun k : ℕ => ∫ ω, clip k (X ω) ∂μ) atTop (𝓝 (∫ ω, X ω ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence X
  · exact fun k => ((clip_measurable k).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  · exact hX
  · intro k
    filter_upwards [hN] with ω hw
    change ‖min (X ω) (k:ℝ)‖ ≤ X ω
    rw [Real.norm_of_nonneg (le_min hw (by positivity))]
    exact min_le_left _ _
  · exact Eventually.of_forall (fun ω => by
      have H : ∀ᶠ k : ℕ in atTop, X ω ≤ (k:ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (X ω)
      exact tendsto_const_nhds.congr' (H.mono (fun k hk => (min_eq_left hk).symm)))

/-- Under the almost-sure fixed-size coupling, convergence of rightmost
means and domination in law imply convergence of minimum first value
means. No independence or unproved tail estimate is needed. -/
theorem coupled_first_value_means {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (R M Upper : ℕ → Ω → ℝ) (Rlim Ylim : Ω → ℝ)
    (hR : ∀ n, Integrable (R n) μ) (hM : ∀ n, Integrable (M n) μ)
    (hU : ∀ n, Integrable (Upper n) μ)
    (hRl : Integrable Rlim μ) (hYl : Integrable Ylim μ)
    (hqR : ∀ n, 0 ≤ᵐ[μ] R n) (hqM : ∀ n, 0 ≤ᵐ[μ] M n) (hqU : ∀ n, 0 ≤ᵐ[μ] Upper n)
    (hqRl : 0 ≤ᵐ[μ] Rlim) (hqYl : 0 ≤ᵐ[μ] Ylim)
    (hRa : ∀ᵐ ω ∂μ, Tendsto (fun n => R n ω) atTop (𝓝 (Rlim ω)))
    (hYa : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Ylim ω)))
    (hdom : ∀ n, M n ≤ᵐ[μ] Upper n)
    (hlaw : ∀ n, μ.map (Upper n) = μ.map (R n))
    (hmean : Tendsto (fun n => ∫ ω, R n ω ∂μ) atTop (𝓝 (∫ ω, Rlim ω ∂μ))) :
    Tendsto (fun n => ∫ ω, M n ω ∂μ) atTop (𝓝 (∫ ω, Ylim ω ∂μ)) := by
  refine tendsto_mean_from_truncations
    (fun n => ∫ ω, R n ω ∂μ) (fun n => ∫ ω, M n ω ∂μ)
    (fun k n => ∫ ω, clip k (R n ω) ∂μ) (fun k n => ∫ ω, clip k (M n ω) ∂μ)
    (∫ ω, Rlim ω ∂μ) (∫ ω, Ylim ω ∂μ)
    (fun k => ∫ ω, clip k (Rlim ω) ∂μ) (fun k => ∫ ω, clip k (Ylim ω) ∂μ)
    hmean (integral_of_clip_converges (fun n => (hR n).aemeasurable) hqR hRa)
    (integral_of_clip_converges (fun n => (hM n).aemeasurable) hqM hYa)
    (integral_clips_tendsto hRl hqRl) (integral_clips_tendsto hYl hqYl) ?_ ?_
  · intro k n
    exact integral_mono_ae (clip_of_nonnegative (hM n).aemeasurable (hqM n) k) (hM n)
      (Eventually.of_forall (fun ω => min_le_left _ _))
  · intro k n
    have H := integral_mono_ae ((hM n).sub (clip_of_nonnegative (hM n).aemeasurable (hqM n) k))
      ((hU n).sub (clip_of_nonnegative (hU n).aemeasurable (hqU n) k))
      ((hdom n).mono (fun ω hw => clipped_tail_dominated (k := (k:ℝ)) hw))
    simp only [Pi.sub_apply] at H
    rw [integral_sub (hM n) (clip_of_nonnegative (hM n).aemeasurable (hqM n) k)] at H
    have HM : StronglyMeasurable (fun x : ℝ => x - clip k x) :=
      (continuous_id.sub (continuous_id.min continuous_const)).stronglyMeasurable
    have HE : (∫ ω, Upper n ω - clip k (Upper n ω) ∂μ) =
        ∫ ω, R n ω - clip k (R n ω) ∂μ := by
      rw [← integral_map (hU n).aemeasurable HM.aestronglyMeasurable,
        ← integral_map (hR n).aemeasurable HM.aestronglyMeasurable,hlaw n]
    rw [HE,integral_sub (hR n) (clip_of_nonnegative (hR n).aemeasurable (hqR n) k)] at H
    exact H

theorem mean_of_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Integrable Y μ) (hN : 0 ≤ᵐ[μ] Y)
    (hS : ∀ y : ℝ, 0 < y → μ.real {ω | y < Y ω} = Real.exp (-y)/(1+y)) :
    (∫ ω, Y ω ∂μ) = ∫ y : ℝ in Ioi 0, Real.exp (-y)/(1+y) := by
  rw [hY.integral_eq_integral_meas_lt hN]
  exact setIntegral_congr_fun measurableSet_Ioi hS

#print axioms coupled_first_value_means
#print axioms mean_of_survival
end KiwiLean.Wave36_4
