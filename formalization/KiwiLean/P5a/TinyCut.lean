module

public import KiwiLean.P5a.TinyCLT
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace KiwiLean.P5a.Tiny
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology ComplexConjugate

set_option maxHeartbeats 1000000
noncomputable section


/-- The frequency cutoff is at a fixed argument of the one-step
characteristic function, not a fixed argument of the rescaled sum. -/
def cut (μ : Measure ℝ) (δ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  if |(√n)⁻¹*t| ≤ δ then freq μ n t else 0

def coreErr (μ : Measure ℝ) (δ σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ‖cut μ δ n t - (bell (σ*t):ℂ)‖

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ δ : ℝ}

@[fun_prop] theorem cut_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) (n : ℕ) :
    Measurable (cut μ δ n) := by
  unfold cut freq
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) measurable_const

@[fun_prop] theorem coreErr_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ σ : ℝ) (n : ℕ) :
    Measurable (coreErr μ δ σ n) := by
  unfold coreErr
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem cut_le (hg : ∀ u : ℝ, |u| ≤ δ → ‖charFun μ u‖ ≤ exp (-(σ*u)^2/4))
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖cut μ δ n t‖ ≤ exp (-(σ^2/4)*t^2) := by
  unfold cut
  split
  next h =>
    rw [freq,norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hg _ h) n).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    have hs : 0 < (√n:ℝ) := by positivity
    rw [show -(σ*((√n)⁻¹*t))^2/4 = (-(σ^2/4)*t^2)/(√n)^2 by field_simp]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
  next => rw [norm_zero]; exact (exp_pos _).le

theorem err_int (hσ : 0 < σ)
    (hg : ∀ u : ℝ, |u| ≤ δ → ‖charFun μ u‖ ≤ exp (-(σ*u)^2/4))
    {n : ℕ} (hn : 0 < n) : Integrable (coreErr μ δ σ n) := by
  have hc : Integrable (cut μ δ n) :=
    (integrable_exp_neg_mul_sq (show 0 < σ^2/4 by positivity)).mono'
      (cut_meas μ δ n).aestronglyMeasurable (ae_of_all _ (cut_le hg hn))
  exact (hc.sub (bell_int hσ).ofReal).norm

theorem coreErr_zero (hσ : 0 < σ) (hm : (∫ x, x ∂μ) = 0)
    (hv : (∫ x, x^2 ∂μ) = σ^2) (hδ : 0 < δ)
    (hg : ∀ u : ℝ, |u| ≤ δ → ‖charFun μ u‖ ≤ exp (-(σ*u)^2/4)) :
    Tendsto (fun n => ∫ t, coreErr μ δ σ n t) atTop (𝓝 0) := by
  have hi := (integrable_exp_neg_mul_sq (show 0 < σ^2/4 by positivity)).add (bell_int hσ)
  have he : (0:ℝ) = ∫ _ : ℝ, (0:ℝ) := (integral_zero _ _).symm
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (coreErr_meas μ δ σ n).aestronglyMeasurable) ?_ hi
    (ae_of_all _ fun t => ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun t => ?_
    change ‖‖cut μ δ n t - (bell (σ*t):ℂ)‖‖ ≤ exp (-(σ^2/4)*t^2) + bell (σ*t)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add (cut_le hg hn t) ?_)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _)]
  · have hs : Tendsto (fun n : ℕ => (√n)⁻¹*t) atTop (𝓝 0) := by
      rw [← zero_mul t]
      exact .mul_const t (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hcut : Tendsto (fun n => cut μ δ n t) atTop (𝓝 (bell (σ*t):ℂ)) := by
      apply (freq_tendsto hσ hm hv t).congr'
      have ha := hs.abs
      rw [abs_zero] at ha
      filter_upwards [ha.eventually (gt_mem_nhds hδ)] with n hn
      change |(√n)⁻¹*t| < δ at hn
      unfold cut
      rw [ite_eq_left hn.le]
    have h := (hcut.sub_const (bell (σ*t):ℂ)).norm
    rw [sub_self,norm_zero] at h
    exact h

end
end KiwiLean.P5a.Tiny
