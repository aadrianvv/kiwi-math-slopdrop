module

public import KiwiLean.P16a.OmegaLowerSupply

/-! The lower estimate for the upper tail of the number of distinct
prime divisors. A single level realizes the large-deviation exponent. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real

namespace OmegaLower

/-- An elementary logarithmic version of the upper Stirling bound. -/
private lemma factorial_upper (k : ℕ) :
    log (k.factorial:ℝ) ≤ k*log k - k + 1 + log k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h := add_pos hk' zero_lt_one
    have hl := log_le_sub_one_of_pos (div_pos hk' h)
    rw [log_div hk'.ne' h.ne'] at hl
    have hl' := mul_le_mul_of_nonneg_right hl h.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hl'
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul h.ne' hf.ne']
    linarith only [ih,hl']

private lemma scale {z η b : ℝ} (hz : 1 < z) (hη : 0 < η)
    (hb : z*log z-z+1+z*η < b) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ z * log (log n) → z * log (log n) < k+1 →
    (n:ℝ)/(log n)^b ≤
      (n:ℝ) * (log 2 / 8) / log n * ((exp (-η) * log (log n))^k / k.factorial) := by
  let e := (b - (z*log z-z+1+z*η))/2
  have he : 0 < e := half_pos (sub_pos.mpr hb)
  have hc := log_pos (show (1:ℝ)<2 by norm_num)
  have hz' := zero_lt_one.trans hz
  have hj := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 1,hj.eventually_ge_atTop 1,
    hj.eventually (Dense.eventually_log_linear he),
    hj.eventually_ge_atTop ((2 + log z - log (log 2/8))/e)]
    with n hn hJ hsmall hconst k hk hk'
  let J := log (log n)
  change 1 ≤ J at hJ
  change log J ≤ e * J at hsmall
  change (2 + log z - log (log 2/8))/e ≤ J at hconst
  have hJ' := zero_lt_one.trans_le hJ
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hn'
  change (k:ℝ) ≤ z*J at hk
  change z*J < (k:ℝ)+1 at hk'
  have hk₀ : 0 < (k:ℝ) := by linarith only [hk',hz,le_mul_of_one_le_right hz'.le hJ]
  have hlog := log_le_log hk₀ hk
  rw [log_mul hz'.ne' hJ'.ne'] at hlog
  have hfac := factorial_upper k
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  change (n:ℝ)/(log n)^b ≤ (n:ℝ) * (log 2 / 8) / log n * ((exp (-η) * J)^k / k.factorial)
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_rpow hl,
    log_mul (by positivity) (by positivity),log_div (by positivity) hl.ne',
    log_mul (by positivity) (by positivity),log_div (by positivity) hf.ne',log_pow,
    log_mul (exp_pos _).ne' hJ'.ne',log_exp]
  have hgap : 2*e*J = (b - (z*log z-z+1+z*η))*J := by unfold e; ring
  linarith only [hfac, hlog, hk', mul_le_mul_of_nonneg_left hlog hk₀.le,
    mul_le_mul_of_nonneg_right hk (add_pos hη (log_pos hz)).le,
    hgap,hsmall,(div_le_iff₀ he).mp hconst]

end OmegaLower

/-- Lower tail-count estimate at every fixed factor z above the mean.
The exponent b can approach the rate function arbitrarily closely. -/
theorem omega_lower {z b : ℝ} (hz : 1 < z) (hb : z*log z-z+1 < b) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/(log n)^b ≤
      (#{x ∈ Icc 1 n | z * log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ) := by
  have hz' := zero_lt_one.trans hz
  let η := (b - (z*log z-z+1))/(2*z)
  have hη : 0 < η := div_pos (sub_pos.mpr hb) (by positivity)
  have hgap : z*log z-z+1+z*η < b := by
    have he : z*η = (b - (z*log z-z+1))/2 := by unfold η; field_simp
    linarith
  have hJ := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [OmegaLower.scale hz hη hgap,
    OmegaLower.supply hz (exp_pos (-η)) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)),
    hJ.eventually_ge_atTop 0] with n hc hs hj
  let k := ⌊z*log (log n)⌋₊
  have hk : (k:ℝ) ≤ z*log (log n) := Nat.floor_le (mul_nonneg hz'.le hj)
  have hk' : z*log (log n) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine (hc k hk hk').trans ((hs k hk).trans (Nat.cast_le.mpr (card_le_card ?_)))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by rw [he,Nat.cast_succ]; exact hk'.le⟩

end KiwiLean.P16a
