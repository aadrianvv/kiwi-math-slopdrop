module

public import KiwiLean.P16a.Primes
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Elementary supply of primes for polynomially sized pools. A central
binomial coefficient supplies an exponential lower bound, while its entire
p-part is at most the upper index for each prime p. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Asymptotics

private lemma central_le_pow_primeCounting (m : ℕ) (hm : 0 < m) :
    m.centralBinom ≤ (2 * m) ^ (Nat.primeCounting (2 * m)) := by
  calc
    _ = ∏ p ∈ Nat.primesLE (2 * m), p ^ m.centralBinom.factorization p := by
      rw [Nat.primesLE_eq_filter_range]
      refine ((prod_subset (filter_subset _ _) ?_).trans (Nat.prod_pow_factorization_centralBinom m)).symm
      intro p hp h
      have hnp : ¬Nat.Prime p := fun hpr ↦ h (mem_filter.mpr ⟨hp, hpr⟩)
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
    _ ≤ ∏ _p ∈ Nat.primesLE (2 * m), 2 * m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact prod_le_prod fun _ _ ↦ Nat.pow_factorization_choose_le (by omega)
    _ = _ := by rw [prod_const, Nat.primesLE_card_eq_primeCounting]

private lemma pow_le_pow_primeCounting (m : ℕ) (hm : 4 ≤ m) :
    2 ^ m ≤ (2 * m) ^ (Nat.primeCounting (2 * m)) := by
  have he := Nat.four_pow_lt_mul_centralBinom m hm
  rw [show 4 = 2 * 2 from rfl, mul_pow] at he
  have h : 2 ^ m * 2 ^ m ≤ 2 ^ m * m.centralBinom :=
    he.le.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)).le)
  exact (Nat.le_of_mul_le_mul_left h (by positivity)).trans (central_le_pow_primeCounting m (by omega))

/-- A Chebyshev lower bound sufficient for all polynomial exponents. -/
theorem primeCounting_mul_log_lower {x : ℝ} (hx : 8 ≤ x) :
    x * (log 2 / 4) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x := by
  let m := ⌊x / 2⌋₊
  have hm : 4 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hlo : x / 4 ≤ (m : ℝ) := by
    unfold m
    linarith only [hx, Nat.lt_floor_add_one (x / 2)]
  have hhi : ((2 * m : ℕ) : ℝ) ≤ x := by
    push_cast
    unfold m
    linarith only [Nat.floor_le (by linarith : 0 ≤ x / 2)]
  have hc : Nat.primeCounting (2 * m) ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (Nat.primesLE_mono (Nat.le_floor hhi))
  have hpow : (2 : ℝ) ^ m ≤ ((2 * m : ℕ) : ℝ) ^ Nat.primeCounting (2 * m) := by
    exact_mod_cast pow_le_pow_primeCounting m hm
  have hlog := log_le_log (by positivity) hpow
  rw [log_pow, log_pow] at hlog
  have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ (m : ℝ) * log 2 := by
      linarith only [mul_le_mul_of_nonneg_right hlo (log_pos (by norm_num : (1 : ℝ) < 2)).le]
    _ ≤ _ := hlog.trans ((mul_le_mul_of_nonneg_left (log_le_log hpos hhi)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (log_nonneg (by linarith))))

/-- Any fixed multiple of a strictly smaller positive power fits in the pool
of primes up to the stated cutoff, for all sufficiently large n. -/
theorem eventually_mul_rpow_le_primeCounting {a b C : ℝ} (ha : 0 < a) (hab : a < b)
    (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (Nat.primeCounting ⌊(n : ℝ) ^ b⌋₊ : ℝ) := by
  have hb := ha.trans hab
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).bound
    (by positivity : 0 < (log 2 / 4) / (C * b))
  have hlarge := (tendsto_rpow_atTop hb).eventually_ge_atTop (8 : ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    tendsto_natCast_atTop_atTop.eventually hlarge, eventually_gt_atTop 0] with n hn hpow hn₀
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hp : 8 ≤ (n : ℝ) ^ b := hpow
  have he : log (n : ℝ) ≤ (log 2 / 4) / (C * b) * (n : ℝ) ^ (b - a) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hn' _)] at hn
    exact (le_abs_self _).trans hn
  apply (mul_le_mul_iff_left₀ (log_pos (show 1 < (n : ℝ) ^ b by linarith))).mp
  refine le_trans ?_ (primeCounting_mul_log_lower hp)
  rw [log_rpow hn']
  calc
    _ ≤ C * (n : ℝ) ^ a * (b * ((log 2 / 4) / (C * b) * (n : ℝ) ^ (b - a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hb.le) (by positivity)
    _ = (n : ℝ) ^ a * (n : ℝ) ^ (b - a) * (log 2 / 4) := by field_simp
    _ = _ := by rw [← Real.rpow_add hn', add_sub_cancel]

theorem eventually_rpow_le_primeCounting {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ (Nat.primeCounting ⌊(n : ℝ) ^ b⌋₊ : ℝ) := by
  simpa only [one_mul] using eventually_mul_rpow_le_primeCounting ha hab zero_lt_one

theorem eventually_mul_rpow_le_primeCounting_sqrt {a C : ℝ} (ha : 0 < a) (hab : a < 1 / 2)
    (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (Nat.primeCounting (Nat.sqrt n) : ℝ) := by
  simpa only [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt] using
    eventually_mul_rpow_le_primeCounting ha hab hC

end KiwiLean.P16a
