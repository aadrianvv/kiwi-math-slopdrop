module

public import KiwiLean.P7a.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

/-! Limit forms of the fixed and growing deficit bounds. -/
namespace KiwiLean.P7a
open Filter Topology

/-- After normalization by n the square-root correction and bounded error vanish. -/
theorem linear_rate {g : ℕ → ℝ} {q L C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, |g n - (q * n / 2 - L * Real.sqrt n)| ≤ C) :
    Tendsto (fun n => g n / n) atTop (𝓝 (q / 2)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hn
  have hm : Tendsto (fun n : ℕ => q / 2 - L / Real.sqrt n) atTop (𝓝 (q / 2)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := q / 2)).sub (hs.const_div_atTop L)
  have hc := hn.const_div_atTop C
  have bounds : ∀ᶠ n : ℕ in atTop,
      q / 2 - L / Real.sqrt n - C / n ≤ g n / n ∧
      g n / n ≤ q / 2 - L / Real.sqrt n + C / n := by
    filter_upwards [h, hn.eventually (eventually_gt_atTop 0)] with n herr hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
    have hs' : L / Real.sqrt n * n = L * Real.sqrt n := by
      calc
        _ = L / Real.sqrt n * (Real.sqrt n * Real.sqrt n) := by
          rw [Real.mul_self_sqrt hn.le]
        _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
    rw [le_div_iff₀ hn, div_le_iff₀ hn]
    constructor <;> linarith only [hs', div_mul_cancel₀ C hn.ne', (abs_le.mp herr).1,
      (abs_le.mp herr).2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hm.sub hc) (by simpa only [add_zero] using hm.add hc)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

/-- The relative estimates imply the asymptotic ratio for growing deficits. -/
theorem growing_rate {g f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * n / (2 * Real.sqrt (2 * f n)) ≤ g n ∧
      g n ≤ (1 + ε) * n / (2 * Real.sqrt (2 * f n))) :
    Tendsto (fun n => g n / ((n : ℝ) / (2 * Real.sqrt (2 * f n)))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h (ε / 2) (half_pos he), hf.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with n hbound hfn hn
  have hpos : 0 < (n : ℝ) / (2 * Real.sqrt (2 * f n)) := by positivity
  rw [Real.dist_eq]
  rw [mul_div_assoc, mul_div_assoc] at hbound
  have hlo := (le_div_iff₀ hpos).mpr hbound.1
  have hhi := (div_le_iff₀ hpos).mpr hbound.2
  exact abs_lt.mpr ⟨by linarith only [hlo, he], by linarith only [hhi, he]⟩

end KiwiLean.P7a
