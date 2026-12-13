module

public import KiwiLean.P16a.QuantileSupplyScale
public import KiwiLean.P16a.QuantileSupplyHarmonic

/-! A sharp weighted count of squarefree products with one further
prime. The cutoff on the component primes leaves almost the full
reciprocal-prime sum available at every extension. -/
@[expose] public section
namespace KiwiLean.P16a.OmegaLower
open Real Filter Finset Quantile
noncomputable section

/-- Count each sequence of k distinct primes with product weight and
divide by k! to forget the ordering. -/
private lemma weight_sharp {P : Finset ℕ} {k : ℕ} {A : ℝ} (ha : 0 < A)
    (hh : ∀ S ⊆ P, S.card ≤ k → A ≤ ∑ p ∈ P \ S, (p:ℝ)⁻¹) :
    A^k / k.factorial ≤ ∑ S ∈ P.powersetCard k, weight S := by
  induction k with
  | zero => simp [weight, base]
  | succ k ih =>
    have hi := ih fun S hs hc => hh S hs (Nat.le_succ_of_le hc)
    have hk : 0 < (k:ℝ)+1 := by positivity
    apply (mul_le_mul_iff_right₀ hk).mp
    rw [← recurrence, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ',
      show ((k:ℝ)+1) * (A * A^k / (((k:ℝ)+1) * k.factorial)) =
        A * (A^k / k.factorial) by field_simp]
    refine (mul_le_mul_of_nonneg_left hi ha.le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hh S hs (hc.trans_le (Nat.le_succ _)))
      (by unfold weight; positivity)

/-- Each deleted prime above the fixed cutoff B costs at most 1/B.
All smaller primes together only cost a constant. -/
private lemma after_deletion {R B : ℕ} {S : Finset ℕ}
    (hb : 0 < (B:ℝ)) (hs : S ⊆ Nat.primesLE R) :
    Dense.harmonic R ≤ (∑ p ∈ Nat.primesLE R \ S, (p:ℝ)⁻¹) +
      Dense.harmonic B + S.card / (B:ℝ) := by
  have hc : ∑ p ∈ S \ Nat.primesLE B, (p:ℝ)⁻¹ ≤ S.card / (B:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ S \ Nat.primesLE B, (B:ℝ)⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h,h'⟩ := mem_sdiff.mp hp
        have hle : B ≤ p := le_of_not_gt fun hlt =>
          h' (Nat.mem_primesLE.mpr ⟨hlt.le,Nat.prime_of_mem_primesLE (hs h)⟩)
        simpa only [one_div] using one_div_le_one_div_of_le hb (Nat.cast_le.mpr hle)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hb.le
  have hi : ∑ p ∈ S ∩ Nat.primesLE B, (p:ℝ)⁻¹ ≤ Dense.harmonic B :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
  unfold Dense.harmonic at *
  rw [← sum_sdiff hs,← sum_inter_add_sum_sdiff S (Nat.primesLE B)]
  linarith only [hc,hi]

/-- Passing to the integer cutoff for the prime pool costs a bounded
amount in the double logarithm. -/
private lemma harmonic_floor {Y : ℝ} (hy : 2*log 2 < Y) :
    log Y - log 2 - 1 ≤ Dense.harmonic ⌊exp Y⌋₊ := by
  let R := ⌊exp Y⌋₊
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have he : 2 < exp Y := (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mp (by linarith)
  have hr : 1 < (R:ℝ) := by
    have := Nat.lt_floor_add_one (exp Y)
    unfold R
    linarith
  have h := log_le_log (exp_pos Y)
    (show exp Y ≤ 2 * R by linarith only [hr,show exp Y < (R:ℝ)+1 from Nat.lt_floor_add_one _])
  rw [log_exp,log_mul (by norm_num) (by linarith : (R:ℝ) ≠ 0)] at h
  have hy' : 0 < Y := by linarith
  have hl := log_le_log (by positivity : 0 < Y/2) (show Y/2 ≤ log R by linarith)
  rw [log_div hy'.ne' (by norm_num)] at hl
  change _ ≤ Dense.harmonic R
  linarith only [hl,harmonic_sharp hr]

/-- The upper cutoff exp(L/(4zJ)) permits all products of at most zJ
primes, and loses only O(log J) from the reciprocal sum. -/
private lemma mass_available {z a : ℝ} (hz : 1 < z) (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ S ⊆ Nat.primesLE ⌊exp (L / (4*z*log L))⌋₊,
      (S.card:ℝ) ≤ z*log L →
      a*log L ≤ ∑ p ∈ Nat.primesLE ⌊exp (L / (4*z*log L))⌋₊ \ S, (p:ℝ)⁻¹ := by
  let e := (1-a)/4
  have he : 0 < e := by unfold e; linarith
  have hz' := zero_lt_one.trans hz
  obtain ⟨B,hB⟩ := exists_nat_gt (z/e)
  have hb : 0 < (B:ℝ) := (div_pos hz' he).trans hB
  have hbe : z ≤ B*e := (div_le_iff₀ he).mp hB.le
  let c := log (4*z) + log 2 + 1 + Dense.harmonic B
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (Dense.eventually_log_linear he),
    tendsto_log_atTop.eventually_ge_atTop (c/e),
    tendsto_log_atTop.eventually_gt_atTop (2*(log (2*log 2) + log (4*z)))]
    with L hl hsmall hc ht S hs hk
  let J := log L
  let Y := L / (4*z*J)
  have hj : 0 < J := log_pos hl
  have hl' := zero_lt_one.trans hl
  have hy : 0 < Y := by unfold Y; positivity
  have hey : log Y = J - log (4*z) - log J := by
    rw [show Y = _ from rfl,log_div hl'.ne' (by positivity),log_mul (by positivity) hj.ne']
    unfold J
    ring
  change log J ≤ e * J at hsmall
  change c/e ≤ J at hc
  change 2*(log (2*log 2) + log (4*z)) < J at ht
  have hy' : 2*log 2 < Y := by
    have := log_pos (show (1:ℝ) < 2 by norm_num)
    apply (log_lt_log_iff (by positivity) hy).mp
    have eh : e ≤ 1/2 := by unfold e; linarith
    linarith only [hey,ht,hsmall,mul_le_mul_of_nonneg_right eh hj.le]
  have hdelete := after_deletion hb hs
  have hcost : S.card / (B:ℝ) ≤ e * J := by
    apply (div_le_iff₀ hb).mpr
    change (S.card:ℝ) ≤ z * J at hk
    linarith only [hk,mul_le_mul_of_nonneg_right hbe hj.le]
  have hconst := (div_le_iff₀ he).mp hc
  unfold c at hconst
  have heq : 4*e*J = (1-a)*J := by unfold e; ring
  change a * J ≤ ∑ p ∈ Nat.primesLE ⌊exp Y⌋₊ \ S, (p:ℝ)⁻¹
  linarith only [harmonic_floor hy',hey,hsmall,hdelete,hcost,hconst,heq,mul_pos he hj]

private lemma pool_small {n k : ℕ} {Y : ℝ} (hn : 1 < (n:ℝ))
    (hy : Y ≤ log n / 4) (hk : k * Y ≤ log n / 4)
    (hz : 8 ≤ exp (log n / 4)) (hz₂ : 8 / log 2 ≤ exp (log n / 4))
    (hl : log n ≤ exp (log n / 4)) :
    let P := Nat.primesLE ⌊exp Y⌋₊
    ∀ S ∈ P.powersetCard k, 8 ≤ (n:ℝ) / base S ∧
      P.card * log n ≤ ((n:ℝ) / base S) * (log 2 / 8) := by
  intro P S hS
  obtain ⟨hs,hkS⟩ := mem_powersetCard.mp hS
  let R := ⌊exp Y⌋₊
  have hR : (R:ℝ) ≤ exp Y := Nat.floor_le (exp_pos _).le
  have hbase : 1 ≤ (base S:ℝ) := by
    exact_mod_cast (show 1 ≤ base S from prod_pos fun p h =>
      (Nat.prime_of_mem_primesLE (hs h)).pos)
  have hbnd : (base S:ℝ) ≤ exp (log n / 4) := by
    have hN : base S ≤ R ^ k := by
      rw [← hkS]
      exact S.prod_le_pow_card (fun p => p) R (fun p h => Nat.le_of_mem_primesLE (hs h))
    refine le_trans (by exact_mod_cast hN : (base S:ℝ) ≤ (R:ℝ)^k)
      ((pow_le_pow_left₀ (by positivity) hR _).trans ?_)
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr hk
  have hP : (P.card : ℝ) ≤ exp (log n / 4) := by
    have hsub : P ⊆ Icc 1 R := fun p h => mem_Icc.mpr
      ⟨(Nat.prime_of_mem_primesLE h).pos,Nat.le_of_mem_primesLE h⟩
    have hPc : P.card ≤ R := by simpa using card_le_card hsub
    exact (Nat.cast_le.mpr hPc).trans (hR.trans (exp_le_exp.mpr hy))
  apply enough_room hz hbase hbnd hl _ hz₂ hP
  rw [← exp_nat_mul,Nat.cast_ofNat,show 4 * (log n / 4) = log n by ring,
    exp_log (by linarith : 0 < (n:ℝ))]

/-- The factor a can be chosen arbitrarily close to one, independently
of n and k. The factorial term is retained at full precision. -/
theorem supply {z a : ℝ} (hz : 1 < z) (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ z * log (log n) →
      (n:ℝ) * (log 2 / 8) / log n * ((a * log (log n))^k / k.factorial) ≤
        (#{x ∈ Icc 1 n | x.primeFactors.card = k+1} : ℝ) := by
  let L (n : ℕ) := log n
  let Z (n : ℕ) := exp (L n / 4)
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto Z atTop atTop :=
    tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ)<4))
  filter_upwards [eventually_gt_atTop 1,(tendsto_log_atTop.comp hl).eventually_ge_atTop 1,
    hl.eventually (mass_available hz ha ha'), ht.eventually_ge_atTop 8,
    ht.eventually_ge_atTop (8/log 2),
    hl.eventually (Dense.eventually_log_linear (by norm_num : (0:ℝ) < 1/4))]
    with n hn hj hm hz₁ hz₂ he k hk
  let J := log (L n)
  let Y := L n / (4*z*J)
  let P := Nat.primesLE ⌊exp Y⌋₊
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl' : 0 < L n := log_pos hn'
  change 1 ≤ J at hj
  have hj' := zero_lt_one.trans_le hj
  have hz' := zero_lt_one.trans hz
  have hy : 0 < Y := by unfold Y; positivity
  have hscale : z*J * Y = log n / 4 := by unfold Y L; field_simp
  have hu : Y ≤ log n / 4 := by
    rw [← hscale]
    exact le_mul_of_one_le_left hy.le (one_le_mul_of_one_le_of_one_le hz.le hj)
  have hsmall := pool_small hn' hu ((mul_le_mul_of_nonneg_right hk hy.le).trans_eq hscale)
    hz₁ hz₂ ((log_le_iff_le_exp hl').mp (he.trans_eq (by ring)))
  have hw : (a*J)^k / k.factorial ≤ ∑ S ∈ P.powersetCard k, weight S :=
    weight_sharp (by positivity) fun S hs hc => hm S hs ((Nat.cast_le.mpr hc).trans hk)
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  exact (mul_le_mul_of_nonneg_left hw
    (by change 0 ≤ (n:ℝ) * (log 2/8) / L n; positivity)).trans
    (supply_from_weight hn' (fun _ h => Nat.prime_of_mem_primesLE h) hsmall)

end
end KiwiLean.P16a.OmegaLower
