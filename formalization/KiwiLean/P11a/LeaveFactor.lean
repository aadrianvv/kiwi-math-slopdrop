import KiwiLean.P11a.UpperScales
import KiwiLean.P11a.FactorSplit
import KiwiLean.P11a.SmoothUpper
import KiwiLean.P11a.OversizePowers

/-! Selection of the final prime for the actual integers in both upper
counts, after the small-integer and oversize-prime-power exclusions. -/

namespace KiwiLean.P11a

open Filter

theorem factor_block_bounds {n y z : ℕ} (hn : n ≠ 0) (hy : 2 ≤ y)
    (hyz : y ≤ z) (hy13 : y^13 ≤ z) (hnz : n ≤ z^4)
    (hc : (intervalDivisors n y z).card = 11)
    (hpowers : ∀ p h : ℕ, p.Prime → 2 ≤ h → p^h ∣ n → p^h ≤ z) :
    (lowFactors n y).prod ≤ y^12 ∧ (middleFactors n y z).length ≤ 11 ∧
      (highFactors n z).length ≤ 3 := by
  refine ⟨?_, ?_, large_multiplicity_le_three hn hnz⟩
  · have hd : (lowFactors n y).prod ∣ n :=
      ⟨(middleFactors n y z).prod * (highFactors n z).prod, by
        rw [← mul_assoc, prod_low_middle_high hn hyz]⟩
    refine le_pow_of_smoothDvd_eleven hn hy hy13 hd (fun p hp => ?_) hc
    have H := Nat.prime_of_mem_primeFactorsList hp
    have hprod := Nat.dvd_of_mem_primeFactorsList hp
    have hmem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp H)
      (fun q hq => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hq).1)) hprod
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · rw [middleFactors_length_eq]
    refine middle_multiplicity_le_eleven hn hc (fun p hp _ hpz => ?_)
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases h : 2 ≤ n.factorization p
    · exact hpowers _ _ hprime h ((hprime.pow_dvd_iff_le_factorization hn).2 le_rfl)
    · interval_cases n.factorization p
      · have hpos := hprime.pos.trans_le hpz
        simpa only [pow_zero] using (show 1 ≤ z by omega)
      · simpa only [pow_one] using hpz

/-- If there is no prime above z, both endpoint counts have at least two
middle-prime occurrences above the final-prime threshold. This leaves a
second large factor available even when one occurrence must be kept. -/
theorem leave_two_middle_factors :
    ∀ᶠ z : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ z^4 →
      (z : ℝ)^2 / L z^2 < (n : ℝ) →
      (intervalDivisors n (cutoff z) z).card = 11 →
      (∀ p h : ℕ, p.Prime → 2 ≤ h → p^h ∣ n → p^h ≤ z) →
      (highFactors n z).isEmpty →
      ∃ p ∈ middleFactors n (cutoff z) z, finalThreshold z < p ∧
        ∃ q ∈ (middleFactors n (cutoff z) z).erase p, finalThreshold z < q := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [upper_cutoff_admissible, leave_one_scale, eventually_ge_atTop (1 : ℕ),
    hJ.eventually (eventually_ge_atTop 2)] with z hz hs hz1 hj n hn hnz hnear hc hp hh
  have hJpow : (0 : ℝ) ≤ J z ^ 100 := by positivity
  have hy : 2 ≤ cutoff z := by
    refine (Nat.le_floor_iff hJpow).mpr ?_
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj 100
    norm_num at h ⊢
    linarith
  have hyz : cutoff z ≤ z :=
    (show cutoff z ≤ cutoff z ^ 13 from by
      nth_rw 1 [← pow_one (cutoff z)]
      exact Nat.pow_le_pow_right (by omega) (by decide)).trans hz
  obtain ⟨ha,hb,_⟩ := factor_block_bounds hn.ne' hy hyz hz hnz hc hp
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hT1 : 1 ≤ finalThreshold z := (Nat.le_floor_iff
    (Real.rpow_nonneg (by positivity) _)).mpr (by
      push_cast
      exact Real.one_le_rpow hzR (by norm_num))
  have hTz : finalThreshold z ≤ z := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (z : ℝ)) _)).trans
      (Real.rpow_le_self_of_one_le hzR (by norm_num : (1 / 20 : ℝ) ≤ 1))
  apply exists_two_large_factors hT1 hTz hb (fun _ hp => (middleFactors_mem hp).2.2)
  by_contra! h
  have hprod := prod_low_middle_high hn.ne' hyz
  rw [List.isEmpty_iff.mp hh, List.prod_nil, mul_one] at hprod
  have hu : n ≤ cutoff z ^ 12 * z * finalThreshold z ^ 10 := by
    rw [← hprod, mul_assoc]
    exact Nat.mul_le_mul ha h
  exact (not_lt_of_ge ((show (n : ℝ) ≤ _ by exact_mod_cast hu).trans hs.le)) hnear

/-- The selected prime can be removed without deleting a prescribed
occurrence of a middle prime. -/
theorem exists_large_in_erase_of_two {l : List ℕ} {T p : ℕ}
    (h : ∃ a ∈ l, T < a ∧ ∃ b ∈ l.erase a, T < b) :
    ∃ q ∈ l.erase p, T < q := by
  obtain ⟨a, ha, haT, b, hb, hbT⟩ := h
  by_cases he : a = p
  · subst p
    exact ⟨b, hb, hbT⟩
  · exact ⟨a, (List.mem_erase_of_ne he).2 ha, haT⟩

/-- Turn exclusion of the counted oversize-power family into the
prime-power constraint used in the block and final-factor arguments. -/
theorem power_le_of_not_mem_oversize {x z n p h : ℕ} (hn : 0 < n)
    (hnx : n ≤ x) (hnot : n ∉ oversizePowerMultiples x z)
    (hp : p.Prime) (hh : 2 ≤ h) (hd : p^h ∣ n) : p^h ≤ z := by
  by_contra! hz
  exact hnot (mem_oversizePowerMultiples hn hnx hp.two_le hh hd hz)

/-- In either endpoint count one may leave a prime after preserving a
specified middle occurrence: use the high block whenever it is nonempty,
otherwise use the second available middle occurrence. -/
theorem leave_factor_keeping_middle :
    ∀ᶠ z : ℕ in atTop, ∀ e : ℕ, e = 2 ∨ e = 4 → ∀ n : ℕ,
      n ∈ counted 11 (z ^ e) (cutoff z) z →
      (z : ℝ)^e / L z^2 < (n : ℝ) →
      n ∉ oversizePowerMultiples (z ^ e) z → ∀ p : ℕ,
      (∃ q ∈ highFactors n z, (z : ℝ) ^ (1 / 20 : ℝ) < (q : ℝ)) ∨
      (∃ q ∈ (middleFactors n (cutoff z) z).erase p,
        (z : ℝ) ^ (1 / 20 : ℝ) < (q : ℝ)) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [leave_two_middle_factors, hL.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop (1 : ℕ)] with z hz hLz hz1 e he n hn hnear hnot p
  obtain ⟨hb,hcount⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn₁,hnx⟩ := Finset.mem_Icc.mp hb
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hTR : (z : ℝ) ^ (1 / 20 : ℝ) ≤ z :=
    Real.rpow_le_self_of_one_le hzR (by norm_num)
  cases hv : highFactors n z with
  | cons q qs =>
    have hq : q ∈ highFactors n z := by simp [hv]
    exact Or.inl ⟨q, by simp, hTR.trans_lt (by exact_mod_cast (highFactors_mem hq).2)⟩
  | nil =>
    have he₁ : 2 ≤ e := by omega
    have he₂ : e ≤ 4 := by omega
    have hnZ := hnx.trans (Nat.pow_le_pow_right (by omega : 0 < z) he₂)
    have hnear' : (z : ℝ)^2 / L z^2 < (n : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hzR he₁) (by positivity : 0 ≤ L z^2)).trans_lt hnear
    have hemp : (highFactors n z).isEmpty := by simp [hv]
    have htwo := hz n (by omega) hnZ hnear' hcount
      (fun q k hq hk hd => power_le_of_not_mem_oversize (by omega) hnx hnot hq hk hd) hemp
    obtain ⟨q,hq,hqT⟩ := exists_large_in_erase_of_two (p := p) htwo
    exact Or.inr ⟨q,hq, Nat.lt_of_floor_lt hqT⟩

#print axioms factor_block_bounds
#print axioms leave_two_middle_factors
#print axioms exists_large_in_erase_of_two
#print axioms power_le_of_not_mem_oversize
#print axioms leave_factor_keeping_middle

end KiwiLean.P11a
