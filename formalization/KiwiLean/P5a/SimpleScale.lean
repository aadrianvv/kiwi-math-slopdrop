module

public import KiwiLean.P5a.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation from dyadic forest widths

Take the adjacent widths bracketing the square root of the horizon. On
the lower side, subadditivity of the mean absorbs a fixed multiple of the
smaller squared width. On the upper side, monotonicity alone suffices.
-/

@[expose] public section
namespace KiwiLean.P5a

open Real Filter MeasureTheory

/-- The predicted order for the longest weakly increasing subsequence of
the simple walk. -/
noncomputable def target (n : ℕ) : ℝ := √n * (log n) ^ (3 / 2 : ℝ)

private theorem dyadic_bracket (N₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      (2 ^ N) ^ 2 ≤ n ∧ n < (2 ^ (N + 1)) ^ 2 := by
  filter_upwards [eventually_ge_atTop ((4 : ℕ) ^ (N₀ + 1))] with n hn
  obtain ⟨N, hl, hu⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by decide : (1 : ℕ) ≤ 4)).trans hn) (by decide : (1 : ℕ) < 4)
  have h := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 4)).mp (hn.trans_lt hu)
  have he (i : ℕ) : (2 ^ i : ℕ) ^ 2 = 4 ^ i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  exact ⟨N, by omega, by omega, (he N).trans_le hl, hu.trans_eq (he _).symm⟩

private theorem target_le_dyadic {n N : ℕ} (hN : 1 ≤ N)
    (hl : (2 ^ N) ^ 2 ≤ n) (hu : n < (2 ^ (N + 1)) ^ 2) :
    target n ≤ 2 * (4 : ℝ) ^ (3 / 2 : ℝ) *
      ((2 : ℝ) ^ N * (log ((2 : ℝ) ^ N)) ^ (3 / 2 : ℝ)) := by
  have h₁ : 1 ≤ (n : ℝ) := by
    exact_mod_cast (one_le_pow₀ (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))).trans hl
  have h₂ : (n : ℝ) ≤ ((2 : ℝ) ^ (N + 1)) ^ 2 := by exact_mod_cast hu.le
  have hs : √n ≤ 2 * (2 : ℝ) ^ N := by
    rw [pow_succ' (2 : ℝ) N] at h₂
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h₂⟩
  have hL : log n ≤ 4 * log ((2 : ℝ) ^ N) := by
    have he := log_le_log (zero_lt_one.trans_le h₁) h₂
    rw [log_pow, log_pow] at he
    rw [log_pow]
    push_cast at he
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [he, mul_le_mul_of_nonneg_right hN' (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hpow := Real.rpow_le_rpow (log_nonneg h₁) hL (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow (by norm_num) (log_nonneg (one_le_pow₀ (by norm_num)))] at hpow
  exact (mul_le_mul hs hpow (Real.rpow_nonneg (log_nonneg h₁) _) (by positivity)).trans_eq
    (by ring)

private theorem dyadic_le_target {n N : ℕ} (hN : 1 ≤ N)
    (hl : (2 ^ N) ^ 2 ≤ n) :
    (2 : ℝ) ^ (N + 1) * (log ((2 : ℝ) ^ (N + 1))) ^ (3 / 2 : ℝ) ≤ 2 * target n := by
  have hl' : ((2 : ℝ) ^ N) ^ 2 ≤ n := by exact_mod_cast hl
  have hs : (2 : ℝ) ^ (N + 1) ≤ 2 * √n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hl') (by norm_num)
  have hL : log ((2 : ℝ) ^ (N + 1)) ≤ log n := by
    apply log_le_log (by positivity)
    apply le_trans _ hl'
    rw [← pow_mul]
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
  have hnn := log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := N + 1))
  unfold target
  rw [← mul_assoc]
  exact mul_le_mul hs (Real.rpow_le_rpow hnn hL (by norm_num))
    (Real.rpow_nonneg hnn _) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}

/-- A sharp lower bound along every sufficiently large dyadic width
extends to every sufficiently large observation horizon. -/
theorem IID.lower_of_dyadic (h : IID X μ) {c : ℝ} (hc : 0 < c) {L : ℕ} (hL : 0 < L)
    (hl : ∀ᶠ N : ℕ in atTop, c * (2 : ℝ)^N * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ) ≤
      meanLis X μ (L * (2 ^ N)^2)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, c' * target n ≤ meanLis X μ n := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 hl
  let C := 2 * (4 : ℝ) ^ (3 / 2 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨c / (C * L), by positivity, ?_⟩
  filter_upwards [dyadic_bracket N₀] with n hn
  obtain ⟨N, hN₀, hN, ha, hb⟩ := hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hL)
  calc
    _ ≤ L * (c / (C * L) * (C * ((2 : ℝ) ^ N * (log ((2 : ℝ) ^ N)) ^ (3 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (target_le_dyadic hN ha hb) (by positivity)) (by positivity)
    _ = c * (2 : ℝ) ^ N * (log ((2 : ℝ) ^ N)) ^ (3 / 2 : ℝ) := by field_simp
    _ ≤ meanLis X μ (L * (2 ^ N) ^ 2) := h₀ N hN₀
    _ ≤ L * meanLis X μ ((2 ^ N) ^ 2) := h.mean_mul L _
    _ ≤ L * meanLis X μ n := mul_le_mul_of_nonneg_left (h.mean_mono ha) (by positivity)

/-- For the upper bound the larger adjacent width suffices. -/
theorem IID.upper_of_dyadic (h : IID X μ) {C : ℝ} (hC : 0 < C) {L : ℕ} (hL : 0 < L)
    (hu : ∀ᶠ N : ℕ in atTop, meanLis X μ (L * (2 ^ N)^2) ≤
      C * (2 : ℝ)^N * (log ((2 : ℝ)^N)) ^ (3 / 2 : ℝ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n in atTop, meanLis X μ n ≤ C' * target n := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 hu
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [dyadic_bracket N₀] with n hn
  obtain ⟨N, hN₀, hN, ha, hb⟩ := hn
  have hsub := hb.le.trans (Nat.le_mul_of_pos_left _ hL)
  apply (h.mean_mono hsub).trans
  apply (h₀ (N + 1) (by omega)).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dyadic_le_target hN ha) hC.le

end KiwiLean.P5a
