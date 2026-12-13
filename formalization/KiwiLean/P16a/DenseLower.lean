module

public import KiwiLean.P16a.DenseLowerProduct

/-! Uniform lower bound at and below the square-root logarithmic transition. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime Topology

namespace Dense

private theorem absorb {ε : ℝ} (he : 0 < ε) : ∀ᶠ v : ℝ in atTop, ∀ F : ℝ, 0 < F →
    log 2 / 128 * v ≤ F * (log v)^2 → (1-ε)*log v ≤ log F := by
  have hc : 0 < log 2 / 128 := by have := log_pos (show (1:ℝ) < 2 by norm_num); positivity
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_log_linear (by positivity : 0 < ε / 4)),
    tendsto_log_atTop.eventually_ge_atTop (-log (log 2 / 128) / (ε/2))]
    with v hv h₁ h₂
  intro F hF hf
  have hp := log_pos hv
  have hh := log_le_log (mul_pos hc (by linarith : 0 < v)) hf
  rw [log_mul hc.ne' (by linarith : v ≠ 0), log_mul hF.ne' (by positivity), log_pow,
    Nat.cast_ofNat] at hh
  linarith only [hh,h₁,(div_le_iff₀ (by positivity : 0 < ε / 2)).mp h₂]

private theorem combine {U J F : ℝ} (hu : 0 ≤ U) (hj : 1 ≤ J)
    (hl : 1 ≤ log (U+J)) (hf : 0 < F)
    (h₁ : log 2 / 64 * J ≤ F)
    (h₂ : J ≤ U → log 2 / 8 * U ≤ F * (log U)^2) :
    log 2 / 128 * (U+J) ≤ F * (log (U+J))^2 := by
  have hc := log_pos (show (1:ℝ)<2 by norm_num)
  rcases le_total U J with h | h
  · have hh : 1 ≤ (log (U+J))^2 := one_le_pow₀ hl
    linarith only [h₁, mul_le_mul_of_nonneg_left h hc.le, le_mul_of_one_le_right hf.le hh]
  · have hu' : 0 < U := by linarith
    have hu₁ := log_nonneg (hj.trans h)
    have hh := (h₂ h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu₁ (log_le_log hu' (le_add_of_nonneg_right (by linarith : 0 ≤ J))) 2) hf.le)
    linarith only [hh,mul_le_mul_of_nonneg_left h hc.le,mul_nonneg hc.le hu]

end Dense
open KiwiLean.P16a.Dense

/-- Uniform estimate for every sufficiently large `n` and every excess
whose total family size is at most `n/32`. -/
theorem dense_lower {ε : ℝ} (he : 0 < ε) (_he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → 32 * (π n + t) ≤ n →
      (1-ε)*log (log ((n:ℝ)/t) + log (log n)) ≤ log (f (π n+t) n) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp from_product
  obtain ⟨D,hD⟩ := eventually_atTop.mp (Dense.absorb he)
  have hlim := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, harmonic_lower, hlim.eventually_ge_atTop B,
    hlim.eventually_ge_atTop D, hlim.eventually_ge_atTop 1,
    hlim.eventually_ge_atTop (exp 1)] with n hn hh hb hd hj hl
  intro t ht hk
  let U := log ((n:ℝ)/t)
  let J := log (log n)
  have hu : 0 ≤ U :=
    log_nonneg ((one_le_div (by positivity : 0 < (t:ℝ))).mpr
      (by exact_mod_cast (show t ≤ n by omega)))
  have hf : 0 < (f (π n+t) n : ℝ) :=
    Nat.cast_pos.mpr (f_pos (by omega) (by omega))
  have hv : J ≤ U+J := le_add_of_nonneg_left hu
  refine hD (U+J) (le_trans hd hv) _ hf (Dense.combine hu hj ?_ hf ?_ ?_)
  · exact (le_log_iff_exp_le (lt_of_lt_of_le (zero_lt_one.trans_le hj) hv)).mpr (le_trans hl hv)
  · unfold J
    linarith only [from_harmonic ht hk hh.2,hh.1]
  · intro h
    exact hB U (le_trans hb h) n t hn ht rfl

/-- Sublinear family sizes in particular satisfy the uniform lower bound. -/
theorem dense_lower_seq {t : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ π n+t n<n)
    (hk : Tendsto (fun n => ((π n+t n:ℕ):ℝ)/n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*log (log ((n:ℝ)/t n) + log (log n)) ≤ log (f (π n+t n) n) := by
  filter_upwards [dense_lower he he', ht, eventually_gt_atTop 0,
    hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))] with n hh h hn hsmall
  apply hh _ h.1
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have h' := (div_lt_iff₀ hn').mp hsmall
  exact_mod_cast (show 32 * ((π n+t n:ℕ):ℝ) ≤ n by linarith)

end KiwiLean.P16a
