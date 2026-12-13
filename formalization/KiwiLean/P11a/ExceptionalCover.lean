import KiwiLean.P11a.PaddedProfiles
import KiwiLean.P11a.PrimeReciprocal
import KiwiLean.P11a.LeaveFactor
import KiwiLean.P11a.DiscardCounts

/-! Cover the integers having an exceptional middle factor using one
designated factor and the padded reciprocal-mass profiles. -/

namespace KiwiLean.P11a
open Finset Filter

noncomputable def middleChoices (z : ℕ) : Finset ℕ :=
  insert 1 (intervalPrimes (cutoff z) z)

noncomputable def highChoices (z : ℕ) : Finset ℕ :=
  insert 1 (intervalPrimes z ((z : ℝ)^4))

noncomputable def lowChoices (z : ℕ) : Finset ℕ := Icc 1 (cutoff z ^ 12)

noncomputable def topChoices (z : ℕ) : Finset ℕ :=
  intervalPrimes ((z : ℝ) ^ (1 - 20 * eta z)) z

noncomputable def exceptionalProfile (z : ℕ) (E : FactorSlot) : List FactorSlot :=
  (lowChoices z, 1) :: E ::
    (List.replicate 11 (middleChoices z, 1) ++ List.replicate 3 (highChoices z, 1))

noncomputable def exceptionalCover (x z : ℕ) (E : FactorSlot) : Finset ℕ :=
  factorCover (finalPrimeFibre x ((z : ℝ)^(1 / 20 : ℝ))) 1 (exceptionalProfile z E)

theorem mem_exceptionalCover_of_factors {x z n a p q : ℕ} {E : FactorSlot}
    {M H : List ℕ} (hn : 0 < n) (hnx : n ≤ x)
    (ha : a ∈ lowChoices z) (hp : p ∈ E.1)
    (hq : q.Prime) (hqT : (z : ℝ)^(1 / 20 : ℝ) < (q : ℝ))
    (hM : M.length ≤ 11) (hH : H.length ≤ 3)
    (hMm : ∀ t ∈ M, t ∈ middleChoices z)
    (hHm : ∀ t ∈ H, t ∈ highChoices z)
    (heq : n = (((a * p ^ E.2) * M.prod) * H.prod) * q) :
    n ∈ exceptionalCover x z E := by
  let F := finalPrimeFibre x ((z : ℝ)^(1 / 20 : ℝ))
  have hm : 0 < (((a * p ^ E.2) * M.prod) * H.prod) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at heq
    omega
  have H0 : n ∈ F (((a * p ^ E.2) * M.prod) * H.prod) := by
    rw [heq]
    exact mem_finalPrimeFibre hm hq hqT (heq ▸ hnx)
  have H1 : n ∈ factorCover F ((a * p ^ E.2) * M.prod)
      (List.replicate 3 (highChoices z, 1)) := by
    simpa using mem_factorCover_replicate_append F
      (S := highChoices z) (by simp [highChoices]) hH hHm (tail := []) H0
  have H2 := mem_factorCover_replicate_append F (S := middleChoices z)
    (by simp [middleChoices]) hM hMm H1
  have H3 := mem_factorCover_cons_of_mem F hp H2
  exact mem_factorCover_cons_of_mem F (s := (lowChoices z, 1)) ha (by simpa using H3)

theorem middleFactors_mem_choices {n y z p : ℕ} (hy : y = cutoff z)
    (hp : p ∈ middleFactors n y z) : p ∈ middleChoices z := by
  obtain ⟨hp0, hpy, hpz⟩ := middleFactors_mem hp
  subst y
  exact mem_insert_of_mem ((mem_intervalPrimes (by positivity)).mpr
    ⟨hp0, by exact_mod_cast hpy, by exact_mod_cast hpz⟩)

theorem highFactors_mem_choices {n z p : ℕ} (hn : n ≤ z ^ 4)
    (hp : p ∈ highFactors n z) : p ∈ highChoices z := by
  obtain ⟨hp0, hpz⟩ := highFactors_mem hp
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [highFactors] at hp
  have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
    (Nat.dvd_of_mem_primeFactorsList (List.mem_filter.mp hp).1)
  exact mem_insert_of_mem ((mem_intervalPrimes (by positivity)).mpr
    ⟨hp0, by exact_mod_cast hpz, by exact_mod_cast hpn.trans hn⟩)

theorem topFactor_mem_cover :
    ∀ᶠ z : ℕ in atTop, ∀ e : ℕ, e = 2 ∨ e = 4 → ∀ n : ℕ,
      n ∈ counted 11 (z ^ e) (cutoff z) z →
      n ∉ smallIntegerDiscard (z ^ e) z → n ∉ oversizePowerMultiples (z ^ e) z →
      ∀ p ∈ middleFactors n (cutoff z) z, p ∈ topChoices z →
      n ∈ exceptionalCover (z ^ e) z (topChoices z, 1) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [leave_factor_keeping_middle, upper_cutoff_admissible,
    eventually_gt_atTop (0 : ℕ), hJ.eventually (eventually_ge_atTop 2)] with z hz hcut hz0 hj
  intro e he n hn hd₀ hd₁ p hp ht
  obtain ⟨hb,hcount⟩ := mem_filter.mp hn
  obtain ⟨hn₁,hnx⟩ := mem_Icc.mp hb
  have hn0 : 0 < n := by omega
  have hnear : (z : ℝ)^e / L z^2 < n := by
    simpa only [Nat.cast_pow] using lt_of_not_mem_smallIntegerDiscard hn0 hd₀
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
  obtain ⟨ha,hM,hH⟩ := factor_block_bounds hn0.ne' hy hyz hcut hnZ hcount
    (fun q k hq hk hqk => power_le_of_not_mem_oversize hn0 hnx hd₁ hq hk hqk)
  let A := lowFactors n (cutoff z)
  let M := middleFactors n (cutoff z) z
  let H := highFactors n z
  have hprod : A.prod * M.prod * H.prod = n := prod_low_middle_high hn0.ne' hyz
  have ha0 : 0 < A.prod := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, zero_mul, zero_mul] at hprod
    omega
  have ha' : A.prod ∈ lowChoices z := mem_Icc.mpr ⟨by omega,ha⟩
  have hMr : (M.erase p).length ≤ 11 := (List.erase_sublist).length_le.trans hM
  have hMm : ∀ t ∈ M, t ∈ middleChoices z := fun _ h => middleFactors_mem_choices rfl h
  have hHm : ∀ t ∈ H, t ∈ highChoices z := fun _ h => highFactors_mem_choices hnZ h
  have hMrP : p * (M.erase p).prod = M.prod := List.prod_erase hp
  rcases hz e he n hn hnear hd₁ p with ⟨q,hq,hqT⟩ | ⟨q,hq,hqT⟩
  · have hHr : (H.erase q).length ≤ 3 := (List.erase_sublist).length_le.trans hH
    have hHrP : q * (H.erase q).prod = H.prod := List.prod_erase hq
    apply mem_exceptionalCover_of_factors (E := (topChoices z,1)) hn0 hnx ha' ht
      (highFactors_mem hq).1 hqT hMr hHr
      (fun t h => hMm t ((List.erase_sublist).subset h))
      (fun t h => hHm t ((List.erase_sublist).subset h))
    conv_lhs => rw [← hprod, ← hMrP, ← hHrP]
    simp only [pow_one]
    ac_rfl
  · have hMr' : ((M.erase p).erase q).length ≤ 11 :=
      (List.erase_sublist).length_le.trans hMr
    have hMrP' : q * ((M.erase p).erase q).prod = (M.erase p).prod := List.prod_erase hq
    have hqM : q ∈ M := (List.erase_sublist).subset hq
    apply mem_exceptionalCover_of_factors (E := (topChoices z,1)) hn0 hnx ha' ht
      (middleFactors_mem hqM).1 hqT hMr' hH
      (fun t h => hMm t ((List.erase_sublist).subset ((List.erase_sublist).subset h))) hHm
    conv_lhs => rw [← hprod, ← hMrP, ← hMrP']
    simp only [pow_one]
    ac_rfl

theorem repeatedFactor_mem_cover :
    ∀ᶠ z : ℕ in atTop, ∀ e : ℕ, e = 2 ∨ e = 4 → ∀ n : ℕ,
      n ∈ counted 11 (z ^ e) (cutoff z) z →
      n ∉ smallIntegerDiscard (z ^ e) z → n ∉ oversizePowerMultiples (z ^ e) z →
      n ∉ largeSquareDiscard (z ^ e) (finalThreshold z) →
      ∀ p : ℕ, 2 ≤ (middleFactors n (cutoff z) z).count p →
      n ∈ exceptionalCover (z ^ e) z (intervalPrimes (cutoff z) z, 2) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [leave_factor_keeping_middle, upper_cutoff_admissible,
    eventually_gt_atTop (0 : ℕ), hJ.eventually (eventually_ge_atTop 2)] with z hz hcut hz0 hj
  intro e he n hn hd₀ hd₁ hd₂ p hp
  obtain ⟨hb,hcount⟩ := mem_filter.mp hn
  obtain ⟨hn₁,hnx⟩ := mem_Icc.mp hb
  have hn0 : 0 < n := by omega
  have hnear : (z : ℝ)^e / L z^2 < n := by
    simpa only [Nat.cast_pow] using lt_of_not_mem_smallIntegerDiscard hn0 hd₀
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
  obtain ⟨ha,hM,hH⟩ := factor_block_bounds hn0.ne' hy hyz hcut hnZ hcount
    (fun q k hq hk hqk => power_le_of_not_mem_oversize hn0 hnx hd₁ hq hk hqk)
  let A := lowFactors n (cutoff z)
  let M := middleFactors n (cutoff z) z
  let H := highFactors n z
  have hprod : A.prod * M.prod * H.prod = n := prod_low_middle_high hn0.ne' hyz
  have ha0 : 0 < A.prod := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, zero_mul, zero_mul] at hprod
    omega
  have ha' : A.prod ∈ lowChoices z := mem_Icc.mpr ⟨by omega,ha⟩
  change 2 ≤ M.count p at hp
  have hpM : p ∈ M := List.count_pos_iff.mp (by omega : 0 < M.count p)
  have hpM' : p ∈ M.erase p := List.count_pos_iff.mp (by
    rw [List.count_erase_self]
    omega)
  let R := (M.erase p).erase p
  have hRprod : p^2 * R.prod = M.prod := by
    calc
      _ = p * (p * R.prod) := by ring
      _ = p * (M.erase p).prod := congrArg (p * ·) (List.prod_erase hpM')
      _ = M.prod := List.prod_erase hpM
  have hpD : p^2 ∣ n := ⟨A.prod * R.prod * H.prod, by
    rw [← hprod, ← hRprod]
    ring⟩
  have hpT : p ≤ finalThreshold z := by
    by_contra! h
    exact hd₂ (mem_largeSquareDiscard hn0 hnx h hpD)
  obtain ⟨hprime,hpy,hpz⟩ := middleFactors_mem hpM
  have hpE : p ∈ intervalPrimes (cutoff z) z :=
    (mem_intervalPrimes (by positivity)).mpr
      ⟨hprime,by exact_mod_cast hpy,by exact_mod_cast hpz⟩
  have hRsub : R.Sublist M := List.erase_sublist.trans List.erase_sublist
  have hR : R.length ≤ 11 := hRsub.length_le.trans hM
  have hRM : ∀ t ∈ R, t ∈ middleChoices z :=
    fun _ h => middleFactors_mem_choices rfl (hRsub.subset h)
  have hHm : ∀ t ∈ H, t ∈ highChoices z := fun _ h => highFactors_mem_choices hnZ h
  rcases hz e he n hn hnear hd₁ p with ⟨q,hq,hqT⟩ | ⟨q,hq,hqT⟩
  · have hHr : (H.erase q).length ≤ 3 := List.erase_sublist.length_le.trans hH
    have hHrP : q * (H.erase q).prod = H.prod := List.prod_erase hq
    apply mem_exceptionalCover_of_factors (E := (intervalPrimes (cutoff z) z,2)) hn0 hnx ha' hpE
      (highFactors_mem hq).1 hqT hR hHr hRM
      (fun t h => hHm t (List.erase_sublist.subset h))
    conv_lhs => rw [← hprod, ← hRprod, ← hHrP]
    ac_rfl
  · have hqT' : finalThreshold z < q :=
      (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg z) _)).mpr hqT
    have hqp : q ≠ p := by omega
    have hqR : q ∈ R := (List.mem_erase_of_ne hqp).mpr hq
    have hRq : (R.erase q).length ≤ 11 := List.erase_sublist.length_le.trans hR
    have hRqP : q * (R.erase q).prod = R.prod := List.prod_erase hqR
    have hqM : q ∈ M := hRsub.subset hqR
    apply mem_exceptionalCover_of_factors (E := (intervalPrimes (cutoff z) z,2)) hn0 hnx ha' hpE
      (middleFactors_mem hqM).1 hqT hRq hH
      (fun t h => hRM t (List.erase_sublist.subset h)) hHm
    conv_lhs => rw [← hprod, ← hRprod, ← hRqP]
    ac_rfl

#print axioms mem_exceptionalCover_of_factors
#print axioms topFactor_mem_cover
#print axioms repeatedFactor_mem_cover

end KiwiLean.P11a
