module

public import KiwiLean.P16a.QuantileRank

/-! Inverting the upper tail of the number of distinct prime factors.
At zero logarithmic deficit, the lower estimate uses normal order. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real Topology

lemma omega_rate_strict {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x*log x-x+1 < y*log y-y+1 := by
  have hx' := zero_lt_one.trans_le hx
  have hy := hx'.trans hxy
  have hr := log_lt_sub_one_of_pos (div_pos hx' hy) ((div_lt_one hy).mpr hxy).ne
  rw [log_div hx'.ne' hy.ne'] at hr
  have hs := mul_lt_mul_of_pos_right hr hy
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne'] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hxy.le (log_nonneg hx)]

private lemma threshold_rank {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hj : 0 < log (log n)) (z : ℝ) :
    z ≤ (omegaQuantile n t:ℝ)/log (log n) ↔
      (t:ℝ) ≤ (#{x ∈ Icc 1 n | z * log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ) := by
  rw [le_div_iff₀ hj,← Nat.ceil_le,le_omegaQuantile ht htn,Nat.cast_le]
  simp only [omegaTail,Nat.ceil_le]

private lemma tail_scale {n t : ℕ} (ht : 1 ≤ t) (hl : 1 < log n) (b : ℝ) :
    log ((n:ℝ)/t) / log (log n) < b ↔ (n:ℝ)/(log n)^b < t := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have := le_antisymm h (Nat.cast_nonneg n)
    norm_num [this] at hl
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hl' := zero_lt_one.trans hl
  rw [div_lt_iff₀ (log_pos hl),← log_rpow hl' b,
    log_lt_log_iff (div_pos hn ht') (rpow_pos_of_pos hl' b),
    div_lt_iff₀ ht',div_lt_iff₀ (rpow_pos_of_pos hl' b),mul_comm _ (t:ℝ)]

/-- Tail estimates on either side of the critical exponent invert to
the desired rank, with ties retained by the real threshold comparison. -/
theorem omega_quantile_limit_of
    (upper : ∀ {z b : ℝ}, 1 < z → b < z*log z-z+1 →
      ∀ᶠ n : ℕ in atTop, (#{x ∈ Icc 1 n | z * log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ)
        ≤ (n:ℝ)/(log n)^b)
    (lower : ∀ {z b : ℝ}, 1 < z → z*log z-z+1 < b →
      ∀ᶠ n : ℕ in atTop, (n:ℝ)/(log n)^b ≤
        (#{x ∈ Icc 1 n | z * log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ))
    (typical : ∀ {η ε : ℝ}, 0 < η → 0 < ε → ε < 1 →
      ∀ᶠ n : ℕ in atTop, (1-η)*n ≤
        (#{x ∈ Icc 1 n | (1-ε)*log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ))
    {t : ℕ → ℕ} {η c a : ℝ} (hη : 0 < η) (_hc : 0 ≤ c) (ha : 1 ≤ a)
    (he : a * log a - a + 1 = c)
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ (t n:ℝ) ≤ (1-η)*n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n) / log (log n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (omegaQuantile n (t n):ℝ)/log (log n)) atTop (𝓝 a) := by
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 1
  have htn : ∀ᶠ n in atTop, t n ≤ n := ht.mono fun n h =>
    Nat.cast_le.mp (h.2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    rcases lt_or_ge x 1 with hx' | hx'
    · obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx' zero_lt_one)
      have hep : 0 < 1-y := by linarith
      have hep' : 1-y < 1 := by linarith [(max_lt_iff.mp hy).2]
      filter_upwards [ht,htn,hl,typical hη hep hep'] with n ht' hn hl' hs
      exact lt_of_lt_of_le (by linarith [(max_lt_iff.mp hy).1])
        ((threshold_rank ht'.1 hn (log_pos hl') (1-(1-y))).mpr (ht'.2.trans hs))
    · obtain ⟨z,hz,hz'⟩ := exists_between hx
      have hz₀ := hx'.trans_lt hz
      have hc' := (omega_rate_strict hz₀.le hz').trans_eq he
      obtain ⟨b,hb,hb'⟩ := exists_between hc'
      filter_upwards [ht,htn,hl,lower hz₀ hb,hu.eventually_const_lt hb']
        with n ht' hn hl' hs hu'
      refine hz.trans_le ((threshold_rank ht'.1 hn (log_pos hl') z).mpr (le_trans ?_ hs))
      exact le_of_not_gt fun h => hu'.not_ge ((tail_scale ht'.1 hl' b).mpr h).le
  · intro z hz
    obtain ⟨b,hb,hb'⟩ := exists_between (he.symm.trans_lt (omega_rate_strict ha hz))
    filter_upwards [ht,htn,hl,upper (ha.trans_lt hz) hb',hu.eventually_lt_const hb]
      with n ht' hn hl' hs hu'
    exact lt_of_not_ge fun h =>
      ((threshold_rank ht'.1 hn (log_pos hl') z).mp h).not_gt
        (hs.trans_lt ((tail_scale ht'.1 hl' b).mp hu'))

end KiwiLean.P16a
