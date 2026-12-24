module

public import KiwiLean.P16a.QuantileSupplyProduct

/-! The primes between a large fixed cutoff and exp(sqrt(log n)) support
all required small products uniformly for k = O(log log n). -/
@[expose] public section
namespace KiwiLean.P16a.Quantile
open Finset Filter Real
noncomputable section

lemma enough_room {n : ℕ} {u z : ℝ} (hz : 8 ≤ z)
    (hu : 1 ≤ u) (huz : u ≤ z) (hl : log n ≤ z) (he : z^4 = n)
    (h₂ : 8 / log 2 ≤ z) {w : ℝ} (hw : w ≤ z) :
    8 ≤ (n:ℝ) / u ∧ w * log n ≤ ((n:ℝ) / u) * (log 2 / 8) := by
  have hc := log_pos (show (1:ℝ) < 2 by norm_num)
  have hz' : 1 ≤ z := by linarith
  have hx : z^3 ≤ (n:ℝ)/u := by
    apply (le_div_iff₀ (by linarith : 0 < u)).mpr
    rw [← he,pow_succ]
    exact mul_le_mul_of_nonneg_left huz (pow_nonneg (by linarith) 3)
  refine ⟨le_trans hz ((le_self_pow₀ hz' (by norm_num : (3:ℕ) ≠ 0)).trans hx),?_⟩
  have hl' : 0 ≤ log n := log_nonneg (by rw [← he]; exact one_le_pow₀ hz')
  refine (mul_le_mul hw hl hl' (by linarith)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ log 2 / 8))
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h₂) (sq_nonneg z)]

private lemma large_harmonic {Y : ℝ} (hy : 2*log 2 ≤ Y) (hy' : 2*log 2 ≤ log Y)
    {R : ℕ} (hr : R = ⌊exp Y⌋₊)
    (h : log 2 / 16 * log (log R) ≤ Dense.harmonic R) :
    log 2 / 32 * log Y ≤ Dense.harmonic R := by
  have hc := log_pos (show (1:ℝ) < 2 by norm_num)
  have hY : 0 < Y := by linarith
  have hr₁ : 1 ≤ R := by rw [hr]; exact Nat.floor_pos.mpr (one_le_exp_iff.mpr hY.le)
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr₁
  have he : exp Y ≤ 2 * R := by
    have hh := Nat.lt_floor_add_one (exp Y)
    rw [← hr] at hh
    linarith
  have hh := log_le_log (exp_pos _) he
  rw [log_exp, log_mul (by positivity) (by linarith : (R:ℝ) ≠ 0)] at hh
  have h' := log_le_log (by positivity : 0 < Y / 2)
    (show Y / 2 ≤ log R by linarith)
  rw [log_div hY.ne' (by norm_num : (2:ℝ) ≠ 0)] at h'
  linarith only [h, mul_le_mul_of_nonneg_left h' hc.le,mul_le_mul_of_nonneg_left hy' hc.le]

private lemma pool_mass {R B k : ℕ} {C Y : ℝ} (hb : 1 ≤ (B:ℝ))
    (hbc : 256 * C ≤ (B:ℝ) * log 2) (hy : 0 < log Y)
    (hR : B ≤ R) (hB : Dense.harmonic B ≤ log 2 / 64 * log Y)
    (hr : log 2 / 32 * log Y ≤ Dense.harmonic R) (hk : (k:ℝ) ≤ C * (2 * log Y)) :
    2 * k * (B:ℝ)⁻¹ ≤
      ∑ p ∈ Nat.primesLE R \ Nat.primesLE B, (p:ℝ)⁻¹ := by
  unfold Dense.harmonic at *
  rw [← sum_sdiff (Nat.primesLE_mono hR)] at hr
  have hh : 2 * (k:ℝ) * (B:ℝ)⁻¹ ≤ log 2 / 64 * log Y := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < (B:ℝ))]
    linarith only [hk, mul_le_mul_of_nonneg_right hbc hy.le]
  linarith

private lemma supply_aux {n k B R : ℕ} {Y C : ℝ} (hc : 0 < C) (hn : 1 < (n:ℝ))
    (hb : 1 ≤ (B:ℝ)) (hbc : 256 * C ≤ (B:ℝ) * log 2)
    (hy : Y = √(log n)) (hy₁ : 4 ≤ Y) (hy₂ : 2*log 2 ≤ Y) (hy₃ : 2*log 2 ≤ log Y)
    (hr : R = ⌊exp Y⌋₊) (hR : B ≤ R) (hB : Dense.harmonic B ≤ log 2 / 64 * log Y)
    (hr' : log 2 / 16 * log (log R) ≤ Dense.harmonic R)
    (hsmall : log Y ≤ 1 / (8*C) * Y)
    (hz : 8 ≤ exp (log n / 4)) (hz₂ : 8 / log 2 ≤ exp (log n / 4))
    (hl : log n ≤ exp (log n / 4)) (hk : (k:ℝ) ≤ C * log (log n)) :
    (n:ℝ) * (log 2 / 8) / log n * ((B:ℝ)⁻¹)^k ≤
      (#{x ∈ Icc 1 n | x.primeFactors.card = k+1} : ℝ) := by
  let P := Nat.primesLE R \ Nat.primesLE B
  have hp (p) (h : p ∈ P) := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  have hh (p) (h : p ∈ P) := Nat.le_of_mem_primesLE (mem_sdiff.mp h).1
  have hb' : 0 < (B:ℝ) := by linarith
  have hpos : 0 < log n := log_pos hn
  have hy' : 0 < Y := by linarith
  have he : Y^2 = log n := by rw [hy,sq_sqrt hpos.le]
  have hk' : (k:ℝ) ≤ C * (2 * log Y) := by
    rwa [← he,log_pow,Nat.cast_ofNat] at hk
  have hy₀ : 0 < log Y := log_pos (by linarith)
  refine finite_supply (P := P) (inv_pos.mpr hb') hn hp ?_
    (pool_mass hb hbc hy₀ hR hB (large_harmonic hy₂ hy₃ hr hr') hk') ?_
  · intro p h
    have hu : B ≤ p := le_of_not_gt (fun h' =>
      (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨h'.le,hp p h⟩))
    simpa only [one_div] using one_div_le_one_div_of_le hb' (Nat.cast_le.mpr hu)
  · intro S hS
    obtain ⟨hs,hkS⟩ := mem_powersetCard.mp hS
    have hbase : 1 ≤ (base S:ℝ) := by
      exact_mod_cast (show 1 ≤ base S from prod_pos fun p h => (hp p (hs h)).pos)
    have hRy : (R:ℝ) ≤ exp Y := by rw [hr]; exact Nat.floor_le (exp_pos _).le
    have hK : (k:ℝ) ≤ Y / 4 := by
      have hh := hsmall
      field_simp at hh
      linarith
    have hbnd : (base S:ℝ) ≤ exp (log n / 4) := by
      have hN : base S ≤ R ^ k := by
        rw [← hkS]
        exact S.prod_le_pow_card (fun p => p) R (fun p h => hh p (hs h))
      refine le_trans (by exact_mod_cast hN : (base S:ℝ) ≤ (R:ℝ)^k)
        ((pow_le_pow_left₀ (by positivity) hRy _).trans ?_)
      rw [← exp_nat_mul,exp_le_exp]
      linarith only [he,mul_le_mul_of_nonneg_right hK hy'.le]
    have hP : (P.card : ℝ) ≤ exp (log n / 4) := by
      have hsub : P ⊆ Icc 1 R := fun p h => mem_Icc.mpr ⟨(hp p h).pos,hh p h⟩
      have hPc : P.card ≤ R := by simpa using card_le_card hsub
      refine (Nat.cast_le.mpr hPc).trans (hRy.trans (exp_le_exp.mpr ?_))
      linarith only [he,mul_le_mul_of_nonneg_right hy₁ hy'.le]
    apply enough_room hz hbase hbnd hl _ hz₂ hP
    rw [← exp_nat_mul,Nat.cast_ofNat,show 4 * (log n / 4) = log n by ring,
      exp_log (by linarith : 0 < (n:ℝ))]

theorem supply_scale {C : ℝ} {B : ℕ} (hc : 0 < C)
    (hb : 1 ≤ (B:ℝ)) (hbc : 256 * C ≤ (B:ℝ) * log 2) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ C * log (log n) →
      (n:ℝ) * (log 2 / 8) / log n * ((B:ℝ)⁻¹)^k ≤
        (#{x ∈ Icc 1 n | x.primeFactors.card = k+1} : ℝ) := by
  let L (n : ℕ) := log n
  let Y (n : ℕ) := √(L n)
  let R (n : ℕ) := ⌊exp (Y n)⌋₊
  let Z (n : ℕ) := exp (L n / 4)
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto Y atTop atTop := tendsto_sqrt_atTop.comp hl
  have hr : Tendsto R atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp hy)
  have hz : Tendsto Z atTop atTop :=
    tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ)<4))
  have hj : Tendsto (fun n => log (Y n)) atTop atTop := tendsto_log_atTop.comp hy
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_gt_atTop 1, hy.eventually_ge_atTop 4,
    hy.eventually_ge_atTop (2*log 2), hj.eventually_ge_atTop (2*log 2),
    hr.eventually_ge_atTop B, hr.eventually Dense.harmonic_lower,
    hj.eventually_ge_atTop (Dense.harmonic B / (log 2 / 64)),
    hy.eventually (Dense.eventually_log_linear (by positivity : 0 < 1 / (8*C))),
    hz.eventually_ge_atTop 8, hz.eventually_ge_atTop (8/log 2),
    hl.eventually (Dense.eventually_log_linear (by norm_num : (0:ℝ) < 1 / 4))]
    with n hn hy₁ hy₂ hy₃ hR hr' hB hsmall hz₁ hz₂ hls
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hzl : L n ≤ exp (L n / 4) := by
    apply (log_le_iff_le_exp (show 0 < L n from log_pos hn')).mp
    exact hls.trans_eq (by ring)
  intro k hk
  exact supply_aux hc hn' hb hbc (R := R n) (Y := Y n) rfl hy₁ hy₂ hy₃ rfl hR
    ((div_le_iff₀' (by positivity : 0 < log 2 / 64)).mp hB) hr'.1 hsmall hz₁ hz₂ hzl hk

end
end KiwiLean.P16a.Quantile
