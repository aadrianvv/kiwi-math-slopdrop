module

public import KiwiLean.P5a.ClockDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Starting the corrected clock estimate at a fourth root of log time

Using this slightly later starting level lets the preliminary estimate
absorb its entire cost by one quadratic inequality. The number of spatial
blocks at the starting level eventually exceeds every fixed power of L.
-/
@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Real Filter Finset
open scoped BigOperators

noncomputable def start (L : ℝ) : ℕ := ⌈L ^ (1 / 4 : ℝ)⌉₊

theorem start_le {L : ℝ} (h : 1 ≤ L) : (start L : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
  have hp := one_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 4)
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)

theorem start_sq {L : ℝ} (h : 1 ≤ L) :
    (start L : ℝ)^2 * L ≤ 4 * L ^ (3 / 2 : ℝ) := by
  have hp : 0 < L := zero_lt_one.trans_le h
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (start_le h) 2) hp.le
  rw [mul_pow,← rpow_mul_natCast hp.le, mul_assoc, ← rpow_add_one hp.ne'] at ht
  norm_num at ht
  convert ht using 2

theorem coarse_absorb {ρ L A C : ℝ} (hr : 0 ≤ ρ) (hL : 1 ≤ L) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (he : ρ/32 ≤ A + C * (√(ρ * L) + L) * start L) :
    ρ ≤ (64*A + 64*C*4 + 1024*C^2*4) * L ^ (3/2:ℝ) := by
  have hL' := zero_le_one.trans hL
  have hp := one_le_rpow hL (by norm_num : (0:ℝ) ≤ 3/2)
  have hs : 1 ≤ (start L : ℝ) := (one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (Nat.le_ceil _)
  have hc' := start_sq hL
  have h₁ := mul_le_mul_of_nonneg_left hp ha
  have h₂ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (show (start L : ℝ) ≤ (start L : ℝ)^2 by
      nlinarith only [hs]) hL').trans hc') hc
  have h₃ := mul_le_mul_of_nonneg_left hc' (sq_nonneg C)
  have h₄ := sq_nonneg (√ρ - 32*C*start L*√L)
  rw [Real.sqrt_mul hr] at he
  rw [sub_sq, Real.sq_sqrt hr, mul_pow, Real.sq_sqrt hL'] at h₄
  linarith only [he,h₁,h₂,h₃,h₄]

theorem start_large (q : ℝ) (hq : 0 < q) :
    ∀ᶠ L : ℝ in atTop, L ^ q ≤ (2:ℝ) ^ start L := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 4)).bound
    (div_pos ht hq)
  filter_upwards [he, eventually_gt_atTop 1] with L hl hL
  have hp := zero_lt_one.trans hL
  simp only [Real.norm_eq_abs, abs_of_pos (log_pos hL), abs_of_pos (rpow_pos_of_pos hp _)] at hl
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hp, log_pow]
  have hc : L ^ (1/4:ℝ) ≤ (start L:ℝ) := Nat.le_ceil _
  calc
    _ ≤ q * (log 2 / q * L ^ (1/4:ℝ)) := mul_le_mul_of_nonneg_left hl hq.le
    _ = L ^ (1/4:ℝ) * log 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc ht.le

end KiwiLean.P5a.ClockGrid
