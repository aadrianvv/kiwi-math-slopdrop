module

public import KiwiLean.P16a.DenseSecondFinite
public import KiwiLean.P16a.DenseLowerProduct

/-! The second dense construction, with paired products sharing one varying
prime. The cutoff for the common prime needs only a Chebyshev bound. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Asymptotics
open scoped Nat.Prime

namespace Second

private lemma prime_supply {z w : ℝ} (hz : 1 ≤ z) (hw : 0 < w)
    (h : log (64 * z) ≤ 2*w) :
    4*z/w ≤ (π ⌊64*z⌋₊ : ℝ) := by
  have hh := primeCounting_mul_log_lower (show 8 ≤ 64*z by linarith)
  have hc : 1/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  rw [div_le_iff₀ hw]
  linarith only [hh, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (π ⌊64*z⌋₊)),
    mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ z)]

private lemma product_budget {n t b : ℕ} {u δ : ℝ}
    (hn : 1 < (n:ℝ)) (ht : 1 ≤ (t:ℝ)) (hu : 1 ≤ u)
    (hid : u = log ((n:ℝ)/t)) (hd : 0 < δ)
    (h₁ : log 64 ≤ δ / 2 * log u)
    (h₂ : log 64 + log (log n) ≤ δ / 2 * u)
    (hb : (b:ℝ) * log u ≤ (1-δ)*u) (hb' : (b:ℝ) * log u ≤ u) :
    (64 * (t:ℝ) * log n) * (64 * u)^b ≤ n := by
  have hn' := zero_lt_one.trans hn
  have ht' := zero_lt_one.trans_le ht
  have hu' := zero_lt_one.trans_le hu
  have hl := log_pos hn
  rw [log_div hn'.ne' ht'.ne'] at hid
  apply (log_le_log_iff (by positivity) hn').mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hl.ne',
    log_mul (by positivity) ht'.ne',log_pow,log_mul (by positivity) hu'.ne']
  linarith only [hid,h₂,hb, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hb' hd.le]

private lemma finite_estimate {n t : ℕ} {u ε δ : ℝ}
    (hn : 1 < (n:ℝ)) (ht : 1 ≤ (t:ℝ)) (hid : u = log ((n:ℝ)/t))
    (hu : 1 ≤ u) (hl : 1 ≤ log u) (hul : 2*u ≤ log n)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hde : 2*δ ≤ ε)
    (h₁ : log 64 ≤ δ / 2 * log u)
    (h₂ : log 64 + log (log n) ≤ δ / 2 * u)
    (h₃ : log u ≤ δ*u) :
    (1-ε)*4*u/log u ≤ (f (π n+t) n:ℝ) := by
  let b := ⌊(1-δ)*u/log u⌋₊
  let x := 64 * u
  let y := 64 * (t:ℝ) * log n
  have hn' := zero_lt_one.trans hn
  have ht' := zero_lt_one.trans_le ht
  have hu' := zero_lt_one.trans_le hu
  have hl' := zero_lt_one.trans_le hl
  have hln := log_pos hn
  have hb : (b:ℝ) * log u ≤ (1-δ)*u := (le_div_iff₀ hl').mp
    (Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hu'.le) hl'.le))
  have hb' : (b:ℝ) * log u ≤ u := by linarith only [hb,mul_pos hd hu']
  have hb₀ : 0 < b := Nat.floor_pos.mpr ((one_le_div hl').mpr
    (by linarith only [h₃,mul_le_mul_of_nonneg_right hd' hu'.le,hu']))
  have he := product_budget hn ht hu hid hd h₁ h₂ hb hb'
  have hx : 1 ≤ x := by unfold x; linarith
  have hxl : log x ≤ 2*log u := by
    unfold x
    rw [log_mul (by positivity) hu'.ne']
    linarith only [h₁,mul_le_mul_of_nonneg_right hd' hl'.le,hl]
  have hxy : x ≤ y := by
    unfold x y
    linarith only [hul,hu,le_mul_of_one_le_left hln.le ht]
  have hy : y ≤ n := (le_mul_of_one_le_right (by unfold y; positivity)
    (one_le_pow₀ (n := b) hx)).trans he
  have hsm : 2*b ≤ π ⌊x⌋₊ := by
    have hs := prime_supply hu hl' hxl
    have hh : 2 * (b:ℝ) ≤ 4 * u / log u := (le_div_iff₀ hl').mpr (by linarith)
    exact_mod_cast hh.trans hs
  have hbg : t + 4*b ≤ π ⌊y⌋₊ := by
    have hu₂ : u ≤ log t := by
      rw [log_div hn'.ne' ht'.ne'] at hid
      linarith
    have hbt : (b:ℝ) ≤ t :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
        (hb'.trans (hu₂.trans ((log_le_sub_one_of_pos ht').trans (by linarith))))
    have he' : 8 ≤ y := by unfold x at hxy; linarith
    have hh := primeCounting_mul_log_lower he'
    have hc : 1/2 ≤ log 2 := by
      have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    have hh' : 8 * (t:ℝ) * log n ≤ (π ⌊y⌋₊:ℝ) * log n := by
      refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left
        (log_le_log (by linarith : 0 < y) hy) (Nat.cast_nonneg _)))
      have hh'' := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ y)
      unfold y at *
      linarith only [hh'']
    have hh'' := (mul_le_mul_iff_left₀ hln).mp hh'
    exact_mod_cast (show (t:ℝ) + 4 * b ≤ π ⌊y⌋₊ by linarith)
  have he' : ⌊y⌋₊ * ⌊x⌋₊^b ≤ n := by
    have hy' := hx.trans hxy
    exact_mod_cast (mul_le_mul (Nat.floor_le (zero_le_one.trans hy'))
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans hx)) b)
      (by positivity) (zero_le_one.trans hy')).trans he
  have hf := finite_lower (by exact_mod_cast ht) hb₀ (Nat.floor_le_of_le (hxy.trans hy))
    (Nat.floor_le_of_le hy) hsm hbg he'
  have hbr : (1-δ)*u < ((b:ℝ)+1) * log u := (div_lt_iff₀ hl').mp (Nat.lt_floor_add_one _)
  have hfr : 4 * (b:ℝ) + 1 ≤ (f (π n+t) n:ℝ) := by exact_mod_cast hf
  rw [div_le_iff₀ hl']
  linarith only [hbr,h₃,mul_le_mul_of_nonneg_right hde hu'.le,
    mul_le_mul_of_nonneg_right hfr hl'.le,hl]

end Second

/-- The second dense lower bound holds in the wider range where the
deficit dominates log log n and is negligible relative to log n. -/
theorem dense_second_lower {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    (hu : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => log n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*4*log ((n:ℝ)/t n)/log (log ((n:ℝ)/t n)) ≤
      (f (π n+t n) n:ℝ) := by
  let δ := min (ε/2) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have hde : 2*δ ≤ ε := by linarith only [show δ ≤ ε/2 from min_le_left _ _]
  let U (n : ℕ) := log ((n:ℝ)/t n)
  have hJ := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hU₀ : ∀ᶠ n in atTop, 0 ≤ U n := by
    filter_upwards [ht] with n hn
    exact log_nonneg ((one_le_div (Nat.cast_pos.mpr hn.1 : 0 < (t n:ℝ))).mpr
      (Nat.cast_le.mpr hn.2))
  have hU : Tendsto U atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [hj.bound (by norm_num : (0:ℝ)<1),hU₀,hJ.eventually_ge_atTop z]
      with n h hn hz
    change ‖log (log n)‖ ≤ 1 * ‖U n‖ at h
    rw [one_mul,Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn] at h
    exact le_trans hz ((le_abs_self _).trans h)
  have hlog := tendsto_log_atTop.comp hU
  filter_upwards [ht,eventually_gt_atTop 1, hj.bound (by positivity : 0 < δ/4),
    hu.bound (by norm_num : (0:ℝ) < 1/2), hU.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (log 64 / (δ/2)),
    hU.eventually (Dense.eventually_log_linear hd), hJ.eventually_ge_atTop (log 64)]
    with n ht' hn hj' hu' hU' hl h₁ h₃ h₄
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := zero_le_one.trans hU'
  change ‖log (log n)‖ ≤ δ / 4 * ‖U n‖ at hj'
  change ‖U n‖ ≤ 1/2 * ‖log n‖ at hu'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp] at hj'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_pos (log_pos hn')] at hu'
  change log 64 ≤ log (log n) at h₄
  refine Second.finite_estimate hn' (by exact_mod_cast ht'.1) rfl hU' hl ?_
    hd hd' hde ((div_le_iff₀' (by positivity : 0 < δ/2)).mp h₁) ?_ h₃
  · change 2 * U n ≤ log n
    linarith
  · change log 64 + log (log n) ≤ δ / 2 * U n
    linarith only [h₄, (le_abs_self _).trans hj']

end KiwiLean.P16a
