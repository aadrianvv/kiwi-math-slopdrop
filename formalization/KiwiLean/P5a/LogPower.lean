module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering the logarithmic exponent

Bounds differing by fixed powers of `log (log n)` give the same limiting
exponent after division by `√n`. These comparisons apply pointwise to a
sample path once the eventual bounds have been established.
-/

@[expose] public section

namespace KiwiLean.P5a

open Real Filter Topology

private theorem loglog_atTop : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Fixed powers of the double logarithm contribute zero to the exponent. -/
theorem loglog_loss_tendsto {A : ℝ} (hA : 0 < A) (a : ℝ) :
    Tendsto (fun n : ℕ => log (A * (log (log n)) ^ a) / log (log n)) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := log A)).div_atTop loglog_atTop
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp loglog_atTop).const_mul a
  have h := h₁.add h₂
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [loglog_atTop.eventually_gt_atTop 0] with n hn
  change log A / log (log n) + a * (log (log (log n)) / log (log n)) = _
  rw [log_mul hA.ne' (by positivity), log_rpow hn, add_div, mul_div_assoc]

variable {L M : ℕ → ℝ} {θ : ℝ}

/-- A pair of eventual comparisons transfers a limiting exponent. The powers
and constants in the two directions can be different. -/
theorem logPower_of_comparison {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hM : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hlim : Tendsto (fun n : ℕ => log (M n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ))
    (hcmp : ∀ᶠ n : ℕ in atTop,
      M n ≤ A * (log (log n)) ^ a * L n ∧ L n ≤ B * (log (log n)) ^ b * M n) :
    Tendsto (fun n : ℕ => log (L n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  have hlo := hlim.sub (loglog_loss_tendsto hA a)
  have hhi := hlim.add (loglog_loss_tendsto hB b)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  have hbounds : ∀ᶠ n : ℕ in atTop,
      log (M n / √(n : ℝ)) / log (log n) -
        log (A * (log (log n)) ^ a) / log (log n) ≤
        log (L n / √(n : ℝ)) / log (log n) ∧
      log (L n / √(n : ℝ)) / log (log n) ≤
        log (M n / √(n : ℝ)) / log (log n) +
        log (B * (log (log n)) ^ b) / log (log n) := by
    filter_upwards [hM, hcmp, loglog_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with n hm hc hlog hn
    have hl : 0 < L n := pos_of_mul_pos_right (hm.trans_le hc.1) (by positivity)
    have hs : 0 < √(n : ℝ) := by positivity
    have h₁ := log_le_log hm hc.1
    have h₂ := log_le_log hl hc.2
    rw [log_mul (by positivity) hl.ne'] at h₁
    rw [log_mul (by positivity) hm.ne'] at h₂
    rw [log_div hm.ne' hs.ne', log_div hl.ne' hs.ne', div_sub_div_same, ← add_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith only [h₁]) hlog.le,
      div_le_div_of_nonneg_right (by linarith only [h₂]) hlog.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- A single logarithmic loss in both directions, with any positive constant. -/
theorem logPower_of_mean_limit_const {K : ℝ} (hK : 0 < K)
    (hcmp : ∀ᶠ n : ℕ in atTop,
      M n ≤ K * log (log n) * L n ∧ L n ≤ K * log (log n) * M n)
    (hM : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hlim : Tendsto (fun n : ℕ => log (M n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ)) :
    Tendsto (fun n : ℕ => log (L n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  apply logPower_of_comparison (a := 1) (b := 1) hK hK hM hlim
  simpa only [Real.rpow_one] using hcmp

/-- Transfer from the limiting mean exponent under the eventual sample-path
bounds with factor `1000 * log (log n)`. -/
theorem logPower_of_mean_limit
    (hcmp : ∀ᶠ n : ℕ in atTop,
      M n ≤ 1000 * log (log n) * L n ∧ L n ≤ 1000 * log (log n) * M n)
    (hM : ∀ᶠ n : ℕ in atTop, 0 < M n)
    (hlim : Tendsto (fun n : ℕ => log (M n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ)) :
    Tendsto (fun n : ℕ => log (L n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  exact logPower_of_mean_limit_const (by positivity) hcmp hM hlim

/-- The mean exponent follows from bounds up to arbitrary fixed powers of
the double logarithm on each side. Positivity follows from the lower bound. -/
theorem logPower_of_order {c C a b : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop,
      c * (√(n : ℝ) * (log n) ^ θ) ≤ (log (log n)) ^ a * M n ∧
      M n ≤ C * (log (log n)) ^ b * (√(n : ℝ) * (log n) ^ θ)) :
    (∀ᶠ n : ℕ in atTop, 0 < M n) ∧
    Tendsto (fun n : ℕ => log (M n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  let f (n : ℕ) := √(n : ℝ) * (log n) ^ θ
  have hf : ∀ᶠ n : ℕ in atTop, 0 < f n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hp := log_pos hn'
    unfold f
    positivity
  have hlim : Tendsto (fun n : ℕ => log (f n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
    refine (tendsto_const_nhds (x := θ)).congr' ?_
    filter_upwards [eventually_gt_atTop 1, loglog_atTop.eventually_gt_atTop 0] with n hn hlog
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := by positivity
    unfold f
    rw [mul_div_cancel_left₀ _ hs.ne', log_rpow (log_pos hn'), mul_div_cancel_right₀ _ hlog.ne']
  constructor
  · filter_upwards [h, hf, loglog_atTop.eventually_gt_atTop 0] with n hn hp hlog
    exact pos_of_mul_pos_right ((mul_pos hc hp).trans_le hn.1) (by positivity)
  · apply logPower_of_comparison (A := c⁻¹) (a := a) (b := b) (by positivity) hC hf hlim
    filter_upwards [h] with n hn
    refine ⟨?_, hn.2⟩
    rw [mul_assoc, le_inv_mul_iff₀ hc]
    exact hn.1

/-- Sharp order gives both eventual positivity and the limiting mean exponent. -/
theorem logPower_of_sharp_order
    (hmean : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (√(n : ℝ) * (log n) ^ θ) ≤ M n ∧ M n ≤ C * (√(n : ℝ) * (log n) ^ θ)) :
    (∀ᶠ n : ℕ in atTop, 0 < M n) ∧
    Tendsto (fun n : ℕ => log (M n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  obtain ⟨c, C, hc, hC, h⟩ := hmean
  apply logPower_of_order (a := 0) (b := 0) hc hC
  simpa only [Real.rpow_zero, one_mul, mul_one] using h

/-- Transfer sharp order of the mean with any positive comparison constant. -/
theorem logPower_of_sharp_mean_const {K : ℝ} (hK : 0 < K)
    (hcmp : ∀ᶠ n : ℕ in atTop,
      M n ≤ K * log (log n) * L n ∧ L n ≤ K * log (log n) * M n)
    (hmean : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (√(n : ℝ) * (log n) ^ θ) ≤ M n ∧ M n ≤ C * (√(n : ℝ) * (log n) ^ θ)) :
    Tendsto (fun n : ℕ => log (L n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  obtain ⟨hM, hlim⟩ := logPower_of_sharp_order hmean
  exact logPower_of_mean_limit_const hK hcmp hM hlim

/-- Sharp order of the mean implies the sample-path exponent whenever the
sample and its mean eventually agree up to `1000 * log (log n)`. -/
theorem logPower_of_sharp_mean
    (hcmp : ∀ᶠ n : ℕ in atTop,
      M n ≤ 1000 * log (log n) * L n ∧ L n ≤ 1000 * log (log n) * M n)
    (hmean : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (√(n : ℝ) * (log n) ^ θ) ≤ M n ∧ M n ≤ C * (√(n : ℝ) * (log n) ^ θ)) :
    Tendsto (fun n : ℕ => log (L n / √(n : ℝ)) / log (log n)) atTop (𝓝 θ) := by
  exact logPower_of_sharp_mean_const (by positivity) hcmp hmean

end KiwiLean.P5a
