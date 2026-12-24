import KiwiLean.P11a.SmallBlock
import KiwiLean.P11a.ExceptionalCover
import Mathlib.Algebra.BigOperators.Associated

/-! Apply the small-block obstructions to the actual lists of prime
factors after both middle-factor exceptions have been excluded. -/

namespace KiwiLean.P11a
open Finset Filter
open scoped BigOperators

noncomputable def smallMiddle (z : ℕ) (M : List ℕ) : List ℕ :=
  M.filter (fun p => (p : ℝ) ≤ (z : ℝ)^(eta z))

private theorem mem_of_prime_dvd_product' {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ q ∈ P, q) : p ∈ P := by
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff (S := P) id).mp h
  rcases (Nat.dvd_prime (hP q hq)).mp hd with hh | hh
  · exact (hp.ne_one hh).elim
  · simpa only [hh] using hq

private theorem lowPrime_dvd_prod {n y p : ℕ} (hp : p.Prime)
    (hd : p ∣ (lowFactors n y).prod) : p ≤ y := by
  have hm := mem_list_primes_of_dvd_prod hp.prime
    (fun q hq => (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hq).1).prime) hd
  exact of_decide_eq_true (List.mem_filter.mp hm).2

private theorem highDivisor_gt {n z d : ℕ} (hc : (highFactors n z).prod ≠ 0)
    (hd : d ∣ (highFactors n z).prod) (hd1 : d ≠ 1) : z < d := by
  have hp := Nat.minFac_prime hd1
  have hm := mem_list_primes_of_dvd_prod hp.prime
    (fun _ h => (highFactors_mem h).1.prime) ((Nat.minFac_dvd d).trans hd)
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hc)
  exact (highFactors_mem hm).2.trans_le (Nat.le_of_dvd hd0 (Nat.minFac_dvd d))

/-- The good integers in the square count have at most one small middle
prime; those in the fourth-power count have at most two. -/
theorem residual_small_count :
    ∀ᶠ z : ℕ in atTop, ∀ e : ℕ, e = 2 ∨ e = 4 → ∀ n : ℕ,
      n ∈ counted 11 (z ^ e) (cutoff z) z →
      n ∉ smallIntegerDiscard (z ^ e) z → n ∉ oversizePowerMultiples (z ^ e) z →
      (middleFactors n (cutoff z) z).Nodup →
      (∀ p ∈ middleFactors n (cutoff z) z, p ∉ topChoices z) →
      (smallMiddle z (middleFactors n (cutoff z) z)).length ≤ if e = 2 then 1 else 2 := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [squareEndpoint_no_twoSmall_no_high, only_small_block_atMostOne,
    upper_cutoff_admissible, eventually_gt_atTop (0 : ℕ),
    hJ.eventually (eventually_ge_atTop 2)] with z hz₂ hz₄ hcut hz0 hj
  intro e he n hn hd₀ hd₁ hm htop
  obtain ⟨hnb,h11⟩ := mem_filter.mp hn
  obtain ⟨hn₁,hnx⟩ := mem_Icc.mp hnb
  have hn0 : 0 < n := by omega
  have hy : 2 ≤ cutoff z := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj 100
    norm_num at h ⊢
    linarith
  have hyz : cutoff z ≤ z :=
    (show cutoff z ≤ cutoff z ^ 13 from by
      nth_rw 1 [← pow_one (cutoff z)]
      exact Nat.pow_le_pow_right (by omega) (by decide)).trans hcut
  have hnZ := hnx.trans (Nat.pow_le_pow_right hz0 (show e ≤ 4 by omega))
  obtain ⟨ha,_,_⟩ := factor_block_bounds hn0.ne' hy hyz hcut hnZ h11
    (fun q k hq hk hqk => power_le_of_not_mem_oversize hn0 hnx hd₁ hq hk hqk)
  let a := (lowFactors n (cutoff z)).prod
  let c := (highFactors n z).prod
  let M := middleFactors n (cutoff z) z
  let P := M.toFinset
  let S := (smallMiddle z M).toFinset
  have hPprod : (∏ p ∈ P,p) = M.prod := by simpa [P, M, id] using List.prod_toFinset id hm
  have hprod : a * (∏ p ∈ P,p) * c = n := by
    rw [hPprod]; exact prod_low_middle_high hn0.ne' hyz
  have ha0 : a ≠ 0 := by
    intro h; rw [h,zero_mul,zero_mul] at hprod; omega
  have hc0 : c ≠ 0 := by
    intro h; rw [h,mul_zero] at hprod; omega
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ cutoff z < p ∧ p ≤ z :=
    middleFactors_mem (List.mem_toFinset.mp hp)
  have hPS : S ⊆ P := fun p hpS => List.mem_toFinset.mpr
    (List.mem_filter.mp (List.mem_toFinset.mp hpS)).1
  have hs (p : ℕ) (hpS : p ∈ S) : (p : ℝ) ≤ (z : ℝ)^(eta z) :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hpS)).2
  have hps (p : ℕ) (hpP : p ∈ P) : (p : ℝ) ≤ (z : ℝ)^(1 - 20 * eta z) := by
    by_contra! h
    obtain ⟨hpr,_,hpu⟩ := hp p hpP
    exact htop p (List.mem_toFinset.mp hpP) ((mem_intervalPrimes
      (Real.rpow_nonneg (Nat.cast_nonneg z) _)).mpr ⟨hpr,h,by exact_mod_cast hpu⟩)
  have hCopA : a.Coprime (∏ p ∈ P,p) := by
    by_contra! h
    obtain ⟨p,hp',hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have H := mem_of_prime_dvd_product' (fun q hq => (hp q hq).1) hp' hpb
    exact (not_le_of_gt (hp p H).2.1) (lowPrime_dvd_prod hp' hpa)
  have hSc : S.card = (smallMiddle z M).length := List.toFinset_card_of_nodup (hm.filter _)
  change (smallMiddle z M).length ≤ _
  rw [← hSc]
  have hSprodDiv : (∏ p ∈ S,p) ∣ n := by
    rw [← hprod]
    have H := prod_dvd_prod_of_subset S P id hPS
    exact H.trans ((dvd_mul_left _ a).trans (dvd_mul_right _ c))
  have hePos : 0 < eta z := by unfold eta; positivity
  have heSM : eta z ≤ (1 / 4 : ℝ) := by
    unfold eta
    rw [one_div]
    refine (inv_le_inv₀ (by positivity) (by norm_num)).mpr ?_
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj 30
    norm_num at h
    linarith
  rcases he with rfl | rfl
  · change S.card ≤ 1
    by_cases hc : c = 1
    · by_contra! hs2
      obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
      have hTP := hTS.trans hPS
      let B := P \ T
      have hbp (p : ℕ) (hpB : p ∈ B) : p ∈ P := (mem_sdiff.mp hpB).1
      have hab : (∏ p ∈ T,p).Coprime (∏ p ∈ B,p) := by
        by_contra! H
        obtain ⟨p,hp',hpt,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
        have h1 := mem_of_prime_dvd_product' (fun q hq => (hp q (hTP hq)).1) hp' hpt
        have h2 := mem_of_prime_dvd_product' (fun q hq => (hp q (hbp q hq)).1) hp' hpb
        exact (mem_sdiff.mp h2).2 h1
      have hn' : n = a * ((∏ p ∈ T,p) * (∏ p ∈ B,p)) := by
        have H := prod_sdiff (f := id) hTP
        simp only [id_eq] at H
        rw [← hprod, hc, mul_one, ← H]
        ac_rfl
      have hnear : (z : ℝ)^2 / L z^2 < n := by
        simpa only [Nat.cast_pow] using lt_of_not_mem_smallIntegerDiscard hn0 hd₀
      exact hz₂ n a T B hn0.ne' ha hnear hT
        (fun p h => ⟨(hp p (hTP h)).1,hs p (hTS h)⟩)
        (fun p h => ⟨(hp p (hbp p h)).1,(hp p (hbp p h)).2.1,hps p (hbp p h)⟩)
        hab hn' h11
    · have hcz : z < c := highDivisor_gt hc0 (dvd_refl _) hc
      have hP := squareEndpoint_atMostOne_middle_with_high hnx ha0 (by omega) hcz
        (fun _ => highDivisor_gt hc0) (fun _ => lowPrime_dvd_prod)
        (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hCopA hprod.symm h11
      exact (card_le_card hPS).trans hP
  · change S.card ≤ 2
    have hc3 := atMostThree_at_small_scale hn0.ne' (by omega) heSM
      (fun p h => ⟨(hp p (hPS h)).1,(hp p (hPS h)).2.1,hs p h⟩) hSprodDiv h11
    by_contra! hc2
    have hS3 : S.card = 3 := by omega
    by_cases heq : S = P
    · have hc1 := hz₄ n a c S ha0 hc0 (by omega) ha (by omega)
        (fun p h => ⟨(hp p (hPS h)).1,(hp p (hPS h)).2.1,hs p h⟩)
        (heq ▸ hCopA) (fun _ => lowPrime_dvd_prod) (fun _ => highDivisor_gt hc0)
        (heq ▸ hprod.symm) h11
      omega
    · obtain ⟨p,hpP,hpS⟩ := not_subset.mp (fun h => heq (Subset.antisymm hPS h))
      have hdP : ((∏ q ∈ S,q) * p) ∣ ∏ q ∈ P,q := by
        have HH := prod_sdiff (f := id) hPS
        simp only [id_eq] at HH
        rw [← HH]
        rw [mul_comm (∏ q ∈ S,q) p]
        exact mul_dvd_mul (dvd_prod_of_mem (fun q : ℕ => q) (mem_sdiff.mpr ⟨hpP,hpS⟩)) (dvd_refl _)
      have hDP : (∏ q ∈ P,q) ∣ n := by
        rw [← hprod]
        exact (dvd_mul_left _ a).trans (dvd_mul_right _ c)
      exact threeSmall_forbid_extra hn0.ne' (by omega) hePos.le hS3
        (fun q h => ⟨(hp q (hPS h)).1,(hp q (hPS h)).2.1,hs q h⟩)
        ⟨(hp p hpP).1,(hp p hpP).2.1,hps p hpP⟩ hpS (hdP.trans hDP) h11

#print axioms residual_small_count

end KiwiLean.P11a
