module

public import KiwiLean.P16a.QuantileSupplyScale

/-! Uniform lower bounds for the size of each small prime-factor level. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

/-- Each level up to any fixed multiple of log log n has mass at least
an inverse power of log n, uniformly in the level. -/
theorem quantile_supply {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ C * log (log n) →
      (n:ℝ) / (log n)^D ≤ (#{x ∈ Icc 1 n | x.primeFactors.card = m} : ℝ) := by
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (256 * C / log 2))
  have hb : 1 ≤ (B:ℝ) := (le_max_left _ _).trans hB.le
  have hbp : 0 < (B:ℝ) := zero_lt_one.trans_le hb
  have hbc : 256 * C ≤ (B:ℝ) * log 2 :=
    (div_le_iff₀ h₂).mp ((le_max_right _ _).trans hB.le)
  have hlb := log_nonneg hb
  refine ⟨2 + C * log B, by positivity, ?_⟩
  have hj := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Quantile.supply_scale hc hb hbc, eventually_gt_atTop 1,
    hj.eventually_ge_atTop (-log (log 2 / 8))] with n hh hn hJ
  intro m hm hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [Nat.cast_succ] at hu
  have hk : (k:ℝ) ≤ C * log (log n) := by linarith
  refine le_trans ?_ (hh k hk)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hn'
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_rpow hl,
    log_mul (by positivity) (by positivity), log_div (by positivity) hl.ne',
    log_mul (by positivity) (by positivity), log_pow, log_inv]
  change -log (log 2 / 8) ≤ log (log n) at hJ
  linarith only [mul_le_mul_of_nonneg_right hk hlb,hJ]

end KiwiLean.P16a
