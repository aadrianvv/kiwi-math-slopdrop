module

public import KiwiLean.P16a.OmegaLowerSupply
public import KiwiLean.P16a.OmegaUpperHarmonic

/-! A uniform count on prime-factor levels up to √(LJ), where
L = log n and J = log L. Use component primes at most exp(L^(1/4)).
Even after the deletion of any √(LJ) entries the pool retains
reciprocal sum at least J/8. -/
@[expose] public section

namespace KiwiLean.P16a.DenseFirst
open Finset Filter Real OmegaLower Quantile

private lemma budget {L : ℝ} (hL : 4 ≤ L)
    (hj : 0 < log L) (hs : log L ≤ (1/16)*√L) :
    √(L * log L) ≤ (⌊L⌋₊:ℝ) ∧ √(L * log L) * √(√L) ≤ L/4 := by
  have hl : 0 < L := by linarith
  have he := sq_sqrt hl.le
  have hd := mul_le_mul_of_nonneg_right hs (sqrt_nonneg L)
  have hc : √(L * log L) * √(√L) ≤ L/4 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (mul_pos hl hj).le,sq_sqrt (sqrt_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left hd hl.le,congrArg (fun x => L*x) he]
  have hroot : 1 ≤ √(√L) := one_le_sqrt.mpr (one_le_sqrt.mpr (by linarith))
  exact ⟨(le_mul_of_one_le_right (sqrt_nonneg _) hroot).trans
    (hc.trans (by linarith only [Nat.lt_floor_add_one L,hL])),hc⟩

private lemma weight_mass :
    ∀ᶠ L : ℝ in atTop, ∀ S ⊆ Nat.primesLE ⌊exp (√(√L))⌋₊,
      (S.card:ℝ) ≤ (⌊L⌋₊:ℝ) →
      log L / 8 ≤ ∑ p ∈ Nat.primesLE ⌊exp (√(√L))⌋₊ \ S, (p:ℝ)⁻¹ := by
  obtain ⟨C,hC⟩ := OmegaUpper.prime_inverse_upper
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually_gt_atTop (2*log 2),
    tendsto_log_atTop.eventually (Dense.eventually_log_linear (by norm_num : (0:ℝ) < 1/16)),
    tendsto_log_atTop.eventually_ge_atTop (16*(C+log 2+2))]
    with L hl hy hs hu S hS hc
  have hL : 0 ≤ L := by linarith
  have hb : 2 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hb' : (1:ℝ) < ⌊L⌋₊ := by exact_mod_cast hb
  have hB := zero_lt_one.trans hb'
  have hlog := log_le_log (log_pos hb') (log_le_log hB (Nat.floor_le hL))
  have hs' : Dense.harmonic ⌊L⌋₊ ≤ log (log L) + C :=
    (hC _ hb).trans (add_le_add_left hlog C)
  have hh := harmonic_floor (show 2*log 2 < √(√L) from hy)
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hL] at hh
  linarith only [hh,hs',hs,hu,after_deletion hB hS,(div_le_one hB).mpr hc]

/-- Supply at all levels needed for the dense lower construction. -/
theorem supply : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ √(log n * log (log n)) →
    (n:ℝ)*(log 2/8)/log n * ((log (log n)/8)^k / k.factorial) ≤
      (#{x ∈ Icc 1 n | x.primeFactors.card = k+1} : ℝ) := by
  let L (n : ℕ) := log n
  let Z (n : ℕ) := exp (L n / 4)
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto Z atTop atTop :=
    tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ)<4))
  have hj := tendsto_log_atTop.comp hl
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/16)
  filter_upwards [eventually_gt_atTop 1,hl.eventually_ge_atTop 4,hj.eventually_ge_atTop 1,
    hl.eventually hlog,hl.eventually weight_mass, ht.eventually_ge_atTop 8,
    ht.eventually_ge_atTop (8/log 2),
    hl.eventually (Dense.eventually_log_linear (by norm_num : (0:ℝ) < 1/4))]
    with n hn hL hj' hsm hm hz₁ hz₂ he k hk
  let J := log (L n)
  let Y := √(√(L n))
  let P := Nat.primesLE ⌊exp Y⌋₊
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl' : 0 < L n := log_pos hn'
  change 1 ≤ J at hj'
  have hJ := zero_lt_one.trans_le hj'
  rw [← sqrt_eq_rpow,norm_eq_abs,norm_eq_abs,abs_of_pos hJ,
    abs_of_nonneg (sqrt_nonneg _)] at hsm
  obtain ⟨hc,hy⟩ := budget hL hJ hsm
  have hb : Y ≤ log n / 4 := (le_mul_of_one_le_left (sqrt_nonneg _)
    (one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ L n by linarith) hj'))).trans hy
  have hsmall := pool_small hn' hb
    ((mul_le_mul_of_nonneg_right hk (sqrt_nonneg _)).trans hy)
    hz₁ hz₂ ((log_le_iff_le_exp hl').mp (he.trans_eq (by ring)))
  have hw : (J/8)^k / k.factorial ≤ ∑ S ∈ P.powersetCard k, weight S :=
    weight_sharp (by positivity) fun S hs h => hm S hs ((Nat.cast_le.mpr h).trans (hk.trans hc))
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  exact (mul_le_mul_of_nonneg_left hw
    (by change 0 ≤ (n:ℝ) * (log 2/8) / L n; positivity)).trans
    (supply_from_weight hn' (fun _ h => Nat.prime_of_mem_primesLE h) hsmall)

end KiwiLean.P16a.DenseFirst
