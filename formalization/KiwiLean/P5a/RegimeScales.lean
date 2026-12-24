module

public import KiwiLean.P5a.QueryOrder
public import KiwiLean.P5a.Tent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choice of the multiscale parameters

Put `t = D^(1/30)`. We use the first `⌊log t / log 16⌋` rounds. This leaves
a factor of `t` in the band cutoff and gives a bound of `t` on the number
of queries. The failure exponent dominates a constant times `t^6`.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

open Real Filter

noncomputable def rounds (D : ℝ) : ℕ := ⌊log D / (30 * log 16)⌋₊

variable {D ε δ t k m a u : ℝ} {h : ℕ}

theorem eventually_scale (he : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 ≤ D ∧ 10^11 ≤ D ^ (1 / 30 : ℝ) ∧
      100 ≤ ε * D ^ (1 / 30 : ℝ) := by
  have hl := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop (10^11),
    hl.eventually_ge_atTop (100 / ε)] with D hD ht ht'
  exact ⟨hD, ht, by rw [mul_comm]; exact (div_le_iff₀ he).mp ht'⟩

theorem scale_identities (hD : 0 < D) (ht : t = D ^ (1 / 30 : ℝ)) :
    t ^ 30 = D ∧ t ^ 12 = D ^ (2 / 5 : ℝ) ∧ t ^ 2 = D ^ (1 / 15 : ℝ) ∧
    ε / t ^ 10 = ε * D ^ (-(1 / 3 : ℝ)) := by
  subst t
  rw [← Real.rpow_mul_natCast hD.le, ← Real.rpow_mul_natCast hD.le,
    ← Real.rpow_mul_natCast hD.le, ← Real.rpow_mul_natCast hD.le,
    Real.rpow_neg hD.le, div_eq_mul_inv ε]
  norm_num

theorem rounds_bounds (ht : 16 ≤ t) (hD : t^30 = D) :
    1 ≤ rounds D ∧ (16 : ℝ) ^ rounds D ≤ t ∧ log t ≤ 2 * rounds D * log 16 := by
  have ht' : 0 < t := by linarith
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 16)
  have he : log D / (30 * log 16) = log t / log 16 := by
    rw [← hD, log_pow]
    norm_num
    field_simp
  have hge : 1 ≤ log t / log 16 := by
    rw [le_div_iff₀ hl, one_mul]
    exact log_le_log (by norm_num) ht
  rw [rounds, he]
  have hp := (Nat.one_le_floor_iff _).mpr hge
  refine ⟨hp, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) ht', log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le (zero_le_one.trans hge))
  · have h := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (log t / log 16))
    have h₁ : 1 ≤ (⌊log t / log 16⌋₊ : ℝ) := by exact_mod_cast hp
    linarith only [h, mul_le_mul_of_nonneg_right h₁ hl.le]

theorem rounds_log (ht : 16 ≤ t) (hD : t^30 = D) (hk : 0 < k) (hk' : k ≤ 2 * t^12) :
    log k ≤ 1000 * rounds D := by
  have h := log_le_log hk hk'
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₁₆ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
  rw [log_mul (by norm_num) (by positivity), log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  obtain ⟨hh, _, hl⟩ := rounds_bounds ht hD
  have hh' : 1 ≤ (rounds D : ℝ) := by exact_mod_cast hh
  linarith only [h, h₂, hl, hh', mul_le_mul_of_nonneg_left h₁₆ (Nat.cast_nonneg (rounds D))]

theorem rounds_scan (hh : (16 : ℝ)^h ≤ t) : (scanLength h : ℝ) ≤ t :=
  le_trans (by exact_mod_cast scanLength_le h : (scanLength h : ℝ) ≤ (16 : ℝ)^h) hh

theorem rounds_slope (ht : 16 ≤ t) (he' : ε ≤ 1)
    (hh : (16 : ℝ)^h ≤ t) : 2 * (ε / t^10) * h ≤ 1 / 4 := by
  have ht' : 0 < t := by linarith
  have h₁ : (h : ℝ) ≤ t :=
    (Nat.cast_le.mpr (scanLength_strictMono.id_le h)).trans (rounds_scan hh)
  have h₂ := pow_le_pow_right₀ (show 1 ≤ t by linarith) (by decide : 2 ≤ 10)
  have h₃ := mul_le_mul he' h₁ (Nat.cast_nonneg h) zero_le_one
  field_simp
  linarith only [h₂, h₃, mul_le_mul_of_nonneg_left ht ht'.le, ht']

theorem rounds_cut (ht : 16 ≤ t) (he : 0 < ε) (he' : 100 ≤ ε * t)
    (hk : t^12 ≤ k) (hh : (16 : ℝ)^h ≤ t) {j : ℕ} (hj : j < h) :
    100 ≤ k * (ε / t^10) * width j := by
  have ht' : 0 < t := by linarith
  have hj' : (16 : ℝ)^j ≤ t := (pow_le_pow_right₀ (by norm_num) hj.le).trans hh
  have hw : (16 : ℝ)^j * width j = 1 := by exact_mod_cast width_grid j
  have hw' := mul_le_mul_of_nonneg_right hj' (width_pos j).le
  rw [hw] at hw'
  calc
    _ ≤ ε * t := he'
    _ ≤ ε * t * (t * width j) := le_mul_of_one_le_right (by positivity) hw'
    _ = t^12 * (ε / t^10) * width j := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity))
      (width_pos j).le

theorem rounds_grid {k : ℕ} (hk : t^12 ≤ k) (ht : 16 ≤ t) (hh : (16 : ℝ)^h ≤ t)
    (hdyad : ∃ r : ℕ, k = 2^r) : TentGrid k h := by
  obtain ⟨r, rfl⟩ := hdyad
  apply tentGrid_of_pow_two
  intro j hj
  have h₁ : (16 : ℝ)^j ≤ t := (pow_le_pow_right₀ (by norm_num) hj.le).trans hh
  have h₂ := pow_le_pow_right₀ (show 1 ≤ t by linarith) (by decide : 2 ≤ 12)
  have h₃ : 2 * (16 : ℝ)^j ≤ ↑(2^r : ℕ) := by nlinarith
  exact_mod_cast h₃

theorem threshold_bounds (ht : 400 ≤ t) (hD : t^30 = D)
    (hk : 1 ≤ k) (hk' : k ≤ 2 * t^12) (ha : 1 ≤ a) (hm : m = D * k * a)
    (hu : u = m / (100 * k)) :
    k * a ≤ m ∧ 2 * k ≤ u ∧ u ≤ m := by
  have hk₀ : 0 < k := by linarith
  have ht₀ : 1 ≤ t := by linarith
  have hD' : 1 ≤ D := hD ▸ one_le_pow₀ ht₀
  have hm' : k * a ≤ m := by
    rw [hm, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hD'
  refine ⟨hm', ?_, ?_⟩
  · have hu' : u = D * a / 100 := by rw [hu, hm]; field_simp
    have ht' : 400 * t^12 ≤ D := calc
      _ ≤ t * t^12 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = t^13 := (pow_succ' _ _).symm
      _ ≤ D := (pow_le_pow_right₀ ht₀ (by decide : 13 ≤ 30)).trans_eq hD
    rw [hu']
    linarith only [hk', ht', le_mul_of_one_le_right (by linarith : 0 ≤ D) ha]
  · rw [hu]
    exact div_le_self (by linarith [show 0 ≤ k * a by positivity]) (by linarith)

/-- With `u = m/(100k)` the quadratic branch is `D/(40000 k²)` and the
linear branch is `D/200`. Both are at least `t⁶/160000`. -/
theorem threshold_rate (ht : 1 ≤ t) (hD : t^30 = D)
    (hk : 0 < k) (hk' : k ≤ 2 * t^12) (ha : 0 < a) (hm : m = D * k * a)
    (hu : u = m / (100 * k)) :
    t^6 / 160000 ≤ min ((u/2)^2 / (m*a*k)) (u/2/a) := by
  have ht' : 0 < t := by linarith
  rw [hu, hm, ← hD]
  apply le_min
  · have h₂ := pow_le_pow_left₀ hk.le hk' 2
    field_simp
    linarith only [h₂]
  · have h₂ := pow_le_pow_right₀ ht (by decide : 6 ≤ 30)
    have he : t^30 * k * a / (100 * k) / 2 / a = t^30 / 200 := by field_simp; norm_num
    rw [he]
    linarith only [h₂, show 0 ≤ t^30 by positivity]

/-- The number of histories is at most `2^t`. On the logarithmic scale,
the union bound and the target power of `D` cost at most `615t`. -/
theorem failure_estimate (ht : 10^11 ≤ t) (hD : t^30 = D)
    (hk : 0 < k) (hk' : k ≤ 2 * t^12) (ha : 0 < a) (hm : m = D * k * a)
    (hu : u = m / (100 * k)) (hh : (16 : ℝ)^h ≤ t) :
    k * ((2 : ℝ)^scanLength h * (2 * exp (-min ((u/2)^2 / (m*a*k)) (u/2/a) / 128))) ≤
      1 / D^20 := by
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hD₀ : 0 < D := hD ▸ by positivity
  have hrate := threshold_rate ht₁ hD hk hk' ha hm hu
  have hlogk := log_le_log hk hk'
  rw [log_mul (by norm_num) (by positivity), log_pow] at hlogk
  have hlogD : log D = 30 * log t := by rw [← hD, log_pow]; norm_num
  have hl₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlt := log_le_sub_one_of_pos ht₀
  have hhist := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (scanLength h))
  have hlogk' : log k ≤ 13 * t := by
    norm_num only [Nat.cast_ofNat] at hlogk
    linarith
  have hgrowth : 10^11 * t ≤ t^6 :=
    (mul_le_mul_of_nonneg_right ht ht₀.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ ht₁ (by decide))
  rw [← log_le_log_iff (by positivity) (by positivity), log_div (by norm_num) (by positivity),
    log_one, log_pow, log_mul hk.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_exp, hlogD]
  norm_num only [Nat.cast_ofNat]
  linarith only [hrate, hlogk', hhist, hl₂, hlt, hgrowth, ht₁, rounds_scan hh]

end KiwiLean.P5a.Query
