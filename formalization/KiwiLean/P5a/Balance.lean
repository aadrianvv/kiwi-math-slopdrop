module

public import KiwiLean.P5a.DriftSharp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the split estimates

The gain lost on failure is at most `20 / D` after normalization. All
variance errors are bounded by a constant times `D^(17/15)`, leaving a
factor `D^(1/5)` to absorb them. The resulting density threshold depends
only on the error constant and the perturbation size.
-/

@[expose] public section
namespace KiwiLean.P5a
open Real Filter

/-- Explicit density threshold for the normalized mean and second moment. -/
noncomputable def balanceThreshold (C ε : ℝ) : ℝ :=
  max 1 (max (7680 / √ε) ((40 * |C| / ε ^ 2) ^ 5))

variable {C ε D k m a δ h T mean variance : ℝ}

theorem balanceThreshold_ge_one (C ε : ℝ) : 1 ≤ balanceThreshold C ε :=
  le_max_left _ _

private theorem grid_width_le (hD : 1 ≤ D) (hk' : k < 2 * D ^ (2 / 5 : ℝ)) :
    k ≤ 2 * D := by
  have h := Real.rpow_le_rpow_of_exponent_le hD (show (2 / 5 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h
  linarith

private theorem cube_scale (hD : 0 < D) :
    D * D ^ (-1 / 3 : ℝ) = (D ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_mul_natCast hD.le, show (1 / 3 : ℝ) * (2 : ℕ) = 1 + (-1 / 3 : ℝ) by norm_num,
    Real.rpow_add hD, Real.rpow_one]

theorem split_sqrt_gain (hε : 0 < ε) (hD : 0 < D) (hk : 0 < k)
    (ha : 0 < a) (hm : m = D * k * a) (hδ : δ = ε * D ^ (-1 / 3 : ℝ)) :
    √(k * a * m * δ) = k * a * √ε * D ^ (1 / 3 : ℝ) := by
  rw [hm, hδ]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← cube_scale hD]
  ring

theorem split_mean_balance (hε : 0 < ε) (hD : balanceThreshold C ε ≤ D)
    (hk : 0 < k) (hk' : k < 2 * D ^ (2 / 5 : ℝ)) (ha : 0 < a)
    (hm : m = D * k * a) (hδ : δ = ε * D ^ (-1 / 3 : ℝ)) (hh : 1 ≤ h)
    (hmean : (h * √(k * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤ mean) :
    √ε / 384 * D ^ (1 / 3 : ℝ) * h ≤ mean := by
  have h₁ := (balanceThreshold_ge_one C ε).trans hD
  have hDp := zero_lt_one.trans_le h₁
  have h₂ : 7680 / √ε ≤ D := le_trans
    ((le_max_left _ _).trans (le_max_right _ _)) hD
  rw [div_le_iff₀ (by positivity)] at h₂
  have herr : 10 * k / D ^ 9 ≤ √ε / 384 := by
    calc
      _ ≤ 20 / D := by
        rw [div_le_div_iff₀ (by positivity) hDp]
        have hpow := pow_le_pow_right₀ h₁ (show 2 ≤ 9 by decide)
        linarith only [hpow, mul_le_mul_of_nonneg_right (grid_width_le h₁ hk') hDp.le]
      _ ≤ _ := by rw [div_le_iff₀ hDp]; linarith only [h₂]
  have hgain : √ε / 384 ≤ √ε / 384 * D ^ (1 / 3 : ℝ) * h :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₁ (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) hh)
  apply le_trans _ hmean
  rw [split_sqrt_gain hε hDp hk ha hm hδ, hm]
  calc
    _ ≤ √ε / 192 * D ^ (1 / 3 : ℝ) * h - 10 * k / D ^ 9 := by linarith only [herr, hgain]
    _ = _ := by field_simp

private theorem split_log_le (hD : 1 ≤ D) (hk : 0 < k) (hk' : k < 2 * D ^ (2 / 5 : ℝ)) :
    1 + log k ≤ 15 * D ^ (1 / 15 : ℝ) := by
  have hDp := zero_lt_one.trans_le hD
  have h := Real.log_le_log hk (grid_width_le hD hk')
  rw [Real.log_mul (by norm_num) hDp.ne'] at h
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hDp (1 / 15 : ℝ))
  rw [Real.log_rpow hDp] at hl
  linarith only [h, hl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem split_error_bound (hD : 1 ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : k < 2 * D ^ (2 / 5 : ℝ))
    (hT : 0 ≤ T) (hT' : T ≤ 1 + D ^ (1 / 15 : ℝ)) :
    1 + k ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹ ≤
      40 * D ^ (17 / 15 : ℝ) := by
  have hDp := zero_lt_one.trans_le hD
  have hkp := (Real.rpow_pos_of_pos hDp _).trans_le hk
  have hu := Real.one_le_rpow hD (by norm_num : (0 : ℝ) ≤ 1 / 15)
  have hT₂ : T ≤ 2 * D ^ (1 / 15 : ℝ) := by linarith only [hu, hT']
  have hpow {z x : ℝ} (hz : 0 ≤ z) (hx : x * 2 ≤ 17 / 15)
      (h : z ≤ 2 * D ^ x) : z ^ 2 ≤ 4 * D ^ (17 / 15 : ℝ) := by
    apply (pow_le_pow_left₀ hz h 2).trans
    rw [mul_pow, ← Real.rpow_mul_natCast hDp.le]
    norm_num
    exact Real.rpow_le_rpow_of_exponent_le hD hx
  have hlog := Real.log_nonneg ((Real.one_le_rpow hD (by norm_num : (0 : ℝ) ≤ 2 / 5)).trans hk)
  have hprod : D * T * (1 + log k) ≤ 30 * D ^ (17 / 15 : ℝ) := by
    calc
      _ ≤ D * (2 * D ^ (1 / 15 : ℝ)) * (15 * D ^ (1 / 15 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT₂ hDp.le)
          (split_log_le hD hkp hk') (by linarith only [hlog]) (by positivity)
      _ = _ := by
        rw [show (17 / 15 : ℝ) = 1 + 1 / 15 + 1 / 15 by norm_num,
          Real.rpow_add hDp, Real.rpow_add hDp, Real.rpow_one]
        ring
  linarith only [hpow hkp.le (by norm_num : (2 / 5 : ℝ) * 2 ≤ 17 / 15) hk'.le,
    hpow hT (by norm_num : (1 / 15 : ℝ) * 2 ≤ 17 / 15) hT₂, hprod,
    Real.one_le_rpow hD (by norm_num : (0 : ℝ) ≤ 17 / 15),
    inv_le_one_of_one_le₀ (one_le_pow₀ hD (n := 18))]

theorem split_variance_balance (hε : 0 < ε) (hD : balanceThreshold C ε ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : k < 2 * D ^ (2 / 5 : ℝ))
    (hδ : δ = ε * D ^ (-1 / 3 : ℝ)) (hh : 1 ≤ h)
    (hT : 0 ≤ T) (hT' : T ≤ 1 + D ^ (1 / 15 : ℝ))
    (hvar : variance ≤ 8 * D ^ 2 * δ ^ 2 * h +
      C * (1 + k ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹)) :
    variance ≤ 9 * ε ^ 2 * D ^ (4 / 3 : ℝ) * h := by
  have h₁ := (balanceThreshold_ge_one C ε).trans hD
  have hDp := zero_lt_one.trans_le h₁
  have hk₁ := (Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 2 / 5)).trans hk
  have hlog := Real.log_nonneg hk₁
  have h₂ : 40 * |C| / ε ^ 2 ≤ D ^ (1 / 5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hDp.le, show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact le_trans ((le_max_right _ _).trans (le_max_right _ _)) hD
  rw [div_le_iff₀ (by positivity)] at h₂
  have hmain : 8 * D ^ 2 * δ ^ 2 * h = 8 * ε ^ 2 * D ^ (4 / 3 : ℝ) * h := by
    rw [hδ, show (4 / 3 : ℝ) = (1 / 3) * (2 : ℕ) * (2 : ℕ) by norm_num,
      Real.rpow_mul_natCast hDp.le, Real.rpow_mul_natCast hDp.le, ← cube_scale hDp]
    ring
  have herr : C * (1 + k ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹) ≤
      ε ^ 2 * D ^ (4 / 3 : ℝ) * h := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hh)
    refine le_trans (mul_le_mul (le_abs_self C) (split_error_bound h₁ hk hk' hT hT')
      (by positivity) (abs_nonneg _)) ?_
    rw [show (4 / 3 : ℝ) = (1 / 5) + 17 / 15 by norm_num, Real.rpow_add hDp]
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ D ^ (17 / 15 : ℝ) by positivity)]
  linarith only [hmain, hvar, herr]

/-- Uniform moment estimates at every density above the explicit threshold. -/
theorem split_balance (hε : 0 < ε) (hD : balanceThreshold C ε ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : k < 2 * D ^ (2 / 5 : ℝ))
    (ha : 0 < a) (hm : m = D * k * a) (hδ : δ = ε * D ^ (-1 / 3 : ℝ))
    (hh : 1 ≤ h) (hT : 0 ≤ T) (hT' : T ≤ 1 + D ^ (1 / 15 : ℝ))
    (hmean : (h * √(k * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤ mean)
    (hvar : variance ≤ 8 * D ^ 2 * δ ^ 2 * h +
      C * (1 + k ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹)) :
    √ε / 384 * D ^ (1 / 3 : ℝ) * h ≤ mean ∧
    variance ≤ 9 * ε ^ 2 * D ^ (4 / 3 : ℝ) * h := by
  have hDp := zero_lt_one.trans_le ((balanceThreshold_ge_one C ε).trans hD)
  exact ⟨split_mean_balance hε hD ((Real.rpow_pos_of_pos hDp _).trans_le hk) hk' ha hm hδ hh hmean,
    split_variance_balance hε hD hk hk' hδ hh hT hT' hvar⟩

theorem eventually_split_balance (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ {k m a δ h T mean variance : ℝ},
      D ^ (2 / 5 : ℝ) ≤ k → k < 2 * D ^ (2 / 5 : ℝ) →
      0 < a → m = D * k * a → δ = ε * D ^ (-1 / 3 : ℝ) →
      1 ≤ h → 0 ≤ T → T ≤ 1 + D ^ (1 / 15 : ℝ) →
      (h * √(k * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤ mean →
      variance ≤ 8 * D ^ 2 * δ ^ 2 * h +
        C * (1 + k ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹) →
      √ε / 384 * D ^ (1 / 3 : ℝ) * h ≤ mean ∧
      variance ≤ 9 * ε ^ 2 * D ^ (4 / 3 : ℝ) * h := by
  filter_upwards [eventually_ge_atTop (balanceThreshold C ε)] with D hD
  intro k m a δ h T mean variance
  exact split_balance hε hD

/-- Choose the perturbation and cutoff together, allowing any additional
lower bound on density from the construction. -/
theorem exists_balance_parameters (C : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (d₀ : ℝ → ℝ) :
    ∃ ε d : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ d₀ ε ≤ d ∧ balanceThreshold C ε ≤ d ∧
      1 < d ∧ (100 / ε) ^ 30 ≤ d ∧ 2 ≤ d * (√ε / 384) ∧
      4 * (9 * ε ^ 2) ≤ √ε / 384 ∧ √ε / 384 / (2 * (12 * log 16)) ≤ 1 := by
  obtain ⟨ε, d, hp, hε, hd, hd', hde, hdc, hb, hg⟩ := exists_query_parameters
    (c := 1 / 384) (C := 9) (by norm_num) (by norm_num) hε₀
    (fun e => max (d₀ e) (balanceThreshold C e))
  rw [max_le_iff] at hd
  rw [show (1 / 384 : ℝ) * √ε = √ε / 384 by ring] at hdc hb hg
  exact ⟨ε, d, hp, hε, hd.1, hd.2, hd', hde, hdc, hb, hg⟩

open scoped Classical in
/-- From the unnormalized gain estimate and the full second moment estimate
to the two drift inequalities required by the ordered forest induction. -/
theorem balanced_split_drift {ι : Type*} [Fintype ι] (p X : ι → ℝ)
    {d : ℝ} {rounds : ℕ}
    (hε : 0 < ε) (hd : 1 < d) (hD : d ≤ D) (hdB : balanceThreshold C ε ≤ d)
    (hdε : (100 / ε) ^ 30 ≤ d) (hdc : 2 ≤ d * (√ε / 384))
    (hb : 4 * (9 * ε ^ 2) ≤ √ε / 384)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : k < 2 * D ^ (2 / 5 : ℝ))
    (ha : 0 < a) (hm : m = D * k * a) (hδ : δ = ε * D ^ (-1 / 3 : ℝ))
    (hstop : ε * k ≤ 100 * D ^ (1 / 3 : ℝ) * 16 ^ rounds)
    (hT : 0 ≤ T) (hT' : T ≤ 1 + D ^ (1 / 15 : ℝ))
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hsupport : ∀ i, X i = 0 ∨ D / 2 ≤ X i)
    (hmean : (rounds * √(k * a * m * δ) / 192 - 10 * k * m / D ^ 10) / (k * a) ≤
      ∑ i, p i * (X i - D))
    (hvar : (∑ i, p i * (X i - D) ^ 2) ≤ 8 * D ^ 2 * δ ^ 2 * rounds +
      C * (1 + k ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹))
    (hfail : (∑ i, p i * (if X i = 0 then 1 else 0)) ≤ 1 / D ^ 20) :
    D ^ (2 / 3 : ℝ) + √ε / 384 / (2 * (12 * log 16)) * log k ≤
      ∑ i, p i * X i ^ (2 / 3 : ℝ) ∧
    (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹ := by
  have hh := (query_rounds_lower hε (hd.trans_le hD) (hdε.trans hD) hk hstop).1
  obtain ⟨hg, hv⟩ := split_balance hε (hdB.trans hD) hk hk' ha hm hδ hh hT hT' hmean hvar
  rw [show √ε / 384 = (1 / 384 : ℝ) * √ε by ring] at hb hdc hg ⊢
  exact query_split_drift p X (by norm_num) hε hd hD hdε hdc hb hk hstop
    hp hsum hsupport hg hv hfail

end KiwiLean.P5a
