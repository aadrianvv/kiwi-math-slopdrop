import KiwiLean.P11a.UpperBlocks
import KiwiLean.P11a.UpperScales
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Cardinality obstructions for the small-prime block after removing
repeated factors and middle factors close to the top of the interval. -/

namespace KiwiLean.P11a
open Finset
open scoped BigOperators

private theorem prime_set_prod_bound {S : Finset ℕ} {z b : ℝ} (hz : 0 ≤ z)
    (h : ∀ p ∈ S, (p : ℝ) ≤ z ^ b) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ≤ z ^ (b * S.card) := by
  push_cast
  rw [Real.rpow_mul hz, Real.rpow_natCast, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) h

/-- Adding any other allowed middle prime to three small primes would
put the entire four-prime product under z, giving at least 15 divisors. -/
theorem threeSmall_forbid_extra {S : Finset ℕ} {n y z q : ℕ} {η : ℝ}
    (hn : n ≠ 0) (hz : 1 ≤ z) (hη : 0 ≤ η) (hS : S.card = 3)
    (hp : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ (z : ℝ)^η)
    (hq : q.Prime ∧ y < q ∧ (q : ℝ) ≤ (z : ℝ)^(1 - 20 * η))
    (hqS : q ∉ S) (hd : ((∏ p ∈ S,p) * q) ∣ n)
    (h11 : (intervalDivisors n y z).card = 11) : False := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : 0 < (z : ℝ) := by linarith
  have hbound := prime_set_prod_bound (z := (z : ℝ)) hz0.le (fun p h => (hp p h).2.2)
  rw [hS] at hbound
  have hprodR : ((∏ p ∈ S, p : ℕ) : ℝ) * (q : ℝ) ≤ z := by
    calc
      _ ≤ (z : ℝ)^(η * 3) * (z : ℝ)^(1 - 20 * η) :=
        mul_le_mul hbound hq.2.2 (by positivity) (Real.rpow_nonneg hz0.le _)
      _ = (z : ℝ)^(η * 3 + (1 - 20 * η)) := (Real.rpow_add hz0 _ _).symm
      _ ≤ _ := Real.rpow_le_self_of_one_le hzR (by linarith)
  have hc : (insert q S).card = 4 := by rw [card_insert_of_notMem hqS, hS]
  have hD : (∏ p ∈ insert q S,p) ∣ n := by rwa [prod_insert hqS, mul_comm]
  have hZ : (∏ p ∈ insert q S,p) ≤ z := by
    rw [prod_insert hqS, mul_comm]
    exact_mod_cast hprodR
  have hp' : ∀ p ∈ insert q S, p.Prime ∧ y < p := by
    intro p h
    rcases mem_insert.mp h with rfl | hs
    · exact ⟨hq.1,hq.2.1⟩
    · exact ⟨(hp p hs).1,(hp p hs).2.1⟩
  have h := subproducts_card_le_interval hn hp' hD hZ
  rw [hc, h11] at h
  norm_num at h

/-- At the square endpoint, two small primes allow at most two other
middle primes after the near-top interval is removed. -/
theorem twoSmall_bound_other {S B : Finset ℕ} {b n y z : ℕ} {η : ℝ}
    (hn : n ≠ 0) (hz : 1 ≤ z) (hη : 0 ≤ η) (hS : S.card = 2)
    (hp : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ (z : ℝ)^η)
    (hab : (∏ p ∈ S,p).Coprime b) (hdvd : (∏ p ∈ S,p)*b ∣ n)
    (hB : B ⊆ b.divisors)
    (hmid : ∀ p ∈ B, y < p ∧ (p : ℝ) ≤ (z : ℝ)^(1 - 20 * η))
    (h11 : (intervalDivisors n y z).card = 11) : B.card ≤ 2 := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : 0 < (z : ℝ) := by linarith
  have hbound := prime_set_prod_bound (z := (z : ℝ)) hz0.le (fun p h => (hp p h).2)
  rw [hS] at hbound
  refine eleven_twoSmall_atMostTwoLayers hn hS (fun p h => (hp p h).1) hab hdvd hB
    (fun p hpB => ⟨(hmid p hpB).1, ?_⟩) h11
  have hh : ((∏ q ∈ S, q : ℕ) : ℝ) * (p : ℝ) ≤ z := by
    calc
      _ ≤ (z : ℝ)^(η * 2) * (z : ℝ)^(1 - 20 * η) :=
        mul_le_mul hbound (hmid p hpB).2 (by positivity) (Real.rpow_nonneg hz0.le _)
      _ = (z : ℝ)^(η * 2 + (1 - 20 * η)) := (Real.rpow_add hz0 _ _).symm
      _ ≤ _ := Real.rpow_le_self_of_one_le hzR (by linarith)
  exact_mod_cast hh

open Filter

/-- At the square endpoint, an integer large enough to retain cannot have
two small primes if its other factors are all in the allowed middle block. -/
theorem squareEndpoint_no_twoSmall_no_high :
    ∀ᶠ z : ℕ in atTop, ∀ (n a : ℕ) (S B : Finset ℕ),
      n ≠ 0 → a ≤ cutoff z ^ 12 →
      (z : ℝ)^2 / L z^2 < (n : ℝ) →
      S.card = 2 →
      (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ (z : ℝ)^(eta z)) →
      (∀ p ∈ B, p.Prime ∧ cutoff z < p ∧ (p : ℝ) ≤ (z : ℝ)^(1 - 20 * eta z)) →
      (∏ p ∈ S,p).Coprime (∏ p ∈ B,p) →
      n = a * ((∏ p ∈ S,p) * (∏ p ∈ B,p)) →
      (intervalDivisors n (cutoff z) z).card = 11 → False := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [upper_scale_comparison, eventually_ge_atTop (1 : ℕ),
    hJ.eventually (eventually_ge_atTop 2), hL.eventually (eventually_gt_atTop 1)] with z hz hz1 hj hLz
  intro n a S B hn ha hnear hS hsmall hmid hcop hprod h11
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hz0 : 0 < (z : ℝ) := by linarith
  have hj0 : 0 < J z := by linarith
  have he : 0 ≤ eta z := by unfold eta; positivity
  have he' : eta z ≤ (1 / 20 : ℝ) := by
    unfold eta
    rw [one_div]
    refine (inv_le_inv₀ (pow_pos hj0 30) (by norm_num)).mpr ?_
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj 30
    norm_num at h
    linarith
  have hB : B ⊆ (∏ p ∈ B,p).divisors := by
    intro p hp
    refine Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hp, ?_⟩
    exact ne_of_gt (prod_pos fun q hq => (hmid q hq).1.pos)
  have hdiv : ((∏ p ∈ S,p) * (∏ p ∈ B,p)) ∣ n := ⟨a, by rwa [mul_comm]⟩
  have hB2 := twoSmall_bound_other hn hz1 he hS hsmall hcop hdiv hB
    (fun p hp => (hmid p hp).2) h11
  have hsp := prime_set_prod_bound (z := (z : ℝ)) hz0.le (fun p hp => (hsmall p hp).2)
  rw [hS] at hsp
  have hbp := prime_set_prod_bound (z := (z : ℝ)) hz0.le (fun p hp => (hmid p hp).2.2)
  have hB2R : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB2
  have hb : ((∏ p ∈ B,p : ℕ) : ℝ) ≤ (z : ℝ) ^ ((1 - 20 * eta z) * 2) :=
    hbp.trans (Real.rpow_le_rpow_of_exponent_le hzR
      (mul_le_mul_of_nonneg_left hB2R (by linarith)))
  have haa : (a : ℝ) ≤ J z ^ 1200 := by
    have hc : (cutoff z : ℝ) ≤ J z ^ 100 := Nat.floor_le (pow_nonneg hj0.le _)
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (cutoff z : ℝ)) hc 12
    rw [← pow_mul] at h
    exact (by exact_mod_cast ha : (a : ℝ) ≤ (cutoff z : ℝ)^12).trans h
  have hnr : (n : ℝ) ≤ J z ^ 1200 * (z : ℝ) ^ (2 - 38 * eta z) := by
    rw [hprod]
    simp only [Nat.cast_mul]
    calc
      _ ≤ J z ^ 1200 * ((z : ℝ) ^ (eta z * 2) * (z : ℝ) ^ ((1 - 20 * eta z) * 2)) :=
        mul_le_mul haa (mul_le_mul hsp hb (by positivity) (Real.rpow_nonneg hz0.le _))
          (by positivity) (pow_nonneg hj0.le _)
      _ = _ := by
        rw [← Real.rpow_add hz0, show eta z * 2 + (1 - 20 * eta z) * 2 = 2 - 38 * eta z by ring]
  have hscale := hz 1200 (by decide) (2 - 38 * eta z) (by linarith)
  have hgt := (div_lt_iff₀ (by positivity : 0 < L z ^ 2)).mp hnear
  exact (not_lt_of_ge
    ((mul_le_mul_of_nonneg_right hnr (by positivity : 0 ≤ L z ^ 2)).trans hscale.le)) hgt

/-- The other square-endpoint case is a complete divisor block: if a
high prime occurs, the full low-and-middle product is below z. -/
theorem squareEndpoint_atMostOne_middle_with_high {n a c y z : ℕ} {S : Finset ℕ}
    (hn : n ≤ z ^ 2) (ha : a ≠ 0) (hy : 1 ≤ y) (hc : z < c)
    (hlarge : ∀ d, d ∣ c → d ≠ 1 → z < d)
    (hsmall : ∀ p, p.Prime → p ∣ a → p ≤ y)
    (hS : ∀ p ∈ S, p.Prime ∧ y < p)
    (hcop : a.Coprime (∏ p ∈ S,p))
    (hprod : n = (a * (∏ p ∈ S,p)) * c)
    (h11 : (intervalDivisors n y z).card = 11) : S.card ≤ 1 := by
  have hc0 : c ≠ 0 := by omega
  have hblock : a * (∏ p ∈ S,p) ≤ z := by
    by_contra! h
    have H' := Nat.mul_lt_mul_of_pos_right h (show 0 < c by omega)
    rw [← hprod] at H'
    have hZ : z * z ≤ z * c := Nat.mul_le_mul_left _ hc.le
    rw [pow_two] at hn
    omega
  have hp0 : (∏ p ∈ S,p) ≠ 0 := ne_of_gt (prod_pos fun p hp => (hS p hp).1.pos)
  rw [hprod, remove_large_factor (mul_ne_zero ha hp0) hc0 hlarge] at h11
  exact eleven_completeBlock_primeProduct ha hy hS hcop hblock hsmall h11

/-- Four small primes already give fifteen distinct interval divisors. -/
theorem atMostThree_at_small_scale {n y z : ℕ} {S : Finset ℕ} {η : ℝ}
    (hn : n ≠ 0) (hz : 1 ≤ z) (he : η ≤ 1 / 4)
    (hp : ∀ p ∈ S, p.Prime ∧ y < p ∧ (p : ℝ) ≤ (z : ℝ)^η)
    (hd : (∏ p ∈ S,p) ∣ n) (h11 : (intervalDivisors n y z).card = 11) :
    S.card ≤ 3 := by
  by_contra! h
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hbound := prime_set_prod_bound (z := (z : ℝ)) (by linarith)
    (fun p hpT => (hp p (hTS hpT)).2.2)
  rw [hT] at hbound
  have hZ : (∏ p ∈ T,p) ≤ z := by
    exact_mod_cast hbound.trans (Real.rpow_le_self_of_one_le hzR (by norm_num; linarith))
  have hD : (∏ p ∈ T,p) ∣ n :=
    (prod_dvd_prod_of_subset T S id hTS).trans hd
  have H := subproducts_card_le_interval hn
    (fun p hpT => ⟨(hp p (hTS hpT)).1,(hp p (hTS hpT)).2.1⟩) hD hZ
  rw [hT,h11] at H
  norm_num at H

/-- If all middle factors are small and there are at most three of them,
their product with the low block fits inside the divisor interval's upper
end. The complete-block obstruction then permits at most one. -/
theorem only_small_block_atMostOne :
    ∀ᶠ z : ℕ in atTop, ∀ (n a c : ℕ) (S : Finset ℕ),
      a ≠ 0 → c ≠ 0 → 1 ≤ cutoff z → a ≤ cutoff z ^ 12 → S.card ≤ 3 →
      (∀ p ∈ S, p.Prime ∧ cutoff z < p ∧ (p : ℝ) ≤ (z : ℝ)^(eta z)) →
      a.Coprime (∏ p ∈ S,p) →
      (∀ p, p.Prime → p ∣ a → p ≤ cutoff z) →
      (∀ d, d ∣ c → d ≠ 1 → z < d) →
      n = (a * (∏ p ∈ S,p)) * c →
      (intervalDivisors n (cutoff z) z).card = 11 → S.card ≤ 1 := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [upper_scale_comparison, eventually_ge_atTop (1 : ℕ),
    hJ.eventually (eventually_ge_atTop 2), hL.eventually (eventually_gt_atTop 1)] with z hz hz1 hj hLz
  intro n a c S ha hc hy hao hS hp hcop hsmall hlarge hprod h11
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hz0 : 0 < (z : ℝ) := by linarith
  have hj0 : 0 < J z := by linarith
  have he : 0 ≤ eta z := by unfold eta; positivity
  have he' : eta z ≤ (1 / 4 : ℝ) := by
    unfold eta
    rw [one_div]
    refine (inv_le_inv₀ (pow_pos hj0 30) (by norm_num)).mpr ?_
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj 30
    norm_num at h
    linarith
  have haa : (a : ℝ) ≤ J z ^ 1200 := by
    have hc' : (cutoff z : ℝ) ≤ J z ^ 100 := Nat.floor_le (pow_nonneg hj0.le _)
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (cutoff z : ℝ)) hc' 12
    rw [← pow_mul] at h
    exact (by exact_mod_cast hao : (a : ℝ) ≤ (cutoff z : ℝ)^12).trans h
  have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
  have hb : ((∏ p ∈ S,p : ℕ) : ℝ) ≤ (z : ℝ) ^ (3 * eta z) :=
    (prime_set_prod_bound hz0.le (fun p h => (hp p h).2.2)).trans
      (Real.rpow_le_rpow_of_exponent_le hzR (by linarith [mul_le_mul_of_nonneg_left hcard he]))
  have hsca := hz 1200 (by decide) (3 * eta z + 1) (by linarith)
  rw [Real.rpow_add hz0, Real.rpow_one] at hsca
  have hL2 : 1 ≤ L z ^ 2 := one_le_pow₀ hLz.le
  have hprodR : (a : ℝ) * ((∏ p ∈ S,p : ℕ) : ℝ) ≤ z := by
    have hu := mul_le_mul haa hb (by positivity) (pow_nonneg hj0.le _)
    have hv : (J z ^ 1200 * (z : ℝ) ^ (3 * eta z)) * (z : ℝ) ≤ (z : ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_left hL2
        (show 0 ≤ (J z ^ 1200 * (z : ℝ) ^ (3 * eta z)) * (z : ℝ) by positivity)
      rw [mul_assoc (J z ^ 1200)] at hh
      simpa only [mul_one, mul_assoc] using hh.trans hsca.le
    apply (mul_le_mul_iff_of_pos_right hz0).mp
    rw [← pow_two]
    exact (mul_le_mul_of_nonneg_right hu hz0.le).trans hv
  have hblock : a * (∏ p ∈ S,p) ≤ z := by exact_mod_cast hprodR
  have hp0 : (∏ p ∈ S,p) ≠ 0 := ne_of_gt (prod_pos fun p h => (hp p h).1.pos)
  rw [hprod, remove_large_factor (mul_ne_zero ha hp0) hc hlarge] at h11
  exact eleven_completeBlock_primeProduct ha hy
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hcop hblock hsmall h11

#print axioms threeSmall_forbid_extra
#print axioms twoSmall_bound_other
#print axioms squareEndpoint_no_twoSmall_no_high
#print axioms squareEndpoint_atMostOne_middle_with_high
#print axioms atMostThree_at_small_scale
#print axioms only_small_block_atMostOne

end KiwiLean.P11a
