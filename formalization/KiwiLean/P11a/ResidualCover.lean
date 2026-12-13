import KiwiLean.P11a.ResidualStructure
import KiwiLean.P11a.UpperMasses

/-! The remaining integers fit one padded profile, with one or two
small-prime slots according to the endpoint. -/

namespace KiwiLean.P11a
open Finset Filter
open scoped BigOperators

noncomputable def otherMiddle (z : ℕ) (M : List ℕ) : List ℕ :=
  M.filter (fun p => (z : ℝ)^(eta z) < (p : ℝ))

noncomputable def smallChoices (z : ℕ) : Finset ℕ :=
  insert 1 (intervalPrimes (cutoff z) ((z : ℝ)^(eta z)))

noncomputable def otherChoices (z : ℕ) : Finset ℕ :=
  insert 1 (intervalPrimes ((z : ℝ)^(eta z)) z)

noncomputable def residualCover (x z j : ℕ) : Finset ℕ :=
  factorCover (finalPrimeFibre x ((z : ℝ)^(1 / 20 : ℝ))) 1
    ((lowChoices z,1) :: List.replicate j (smallChoices z,1) ++
      List.replicate 11 (otherChoices z,1) ++ List.replicate 3 (highChoices z,1))

private theorem small_other_prod (z : ℕ) (M : List ℕ) :
    (smallMiddle z M).prod * (otherMiddle z M).prod = M.prod := by
  simpa [smallMiddle, otherMiddle] using List.prod_map_filter_mul_prod_map_filter_not
    (fun p : ℕ => (p : ℝ) ≤ (z : ℝ)^(eta z)) (id : ℕ → ℕ) M

private theorem mem_residualCover_of_factors {x z n a q j : ℕ} {M H : List ℕ}
    (hn : 0 < n) (hnx : n ≤ x)
    (ha : a ∈ lowChoices z)
    (hq : q.Prime) (hqT : (z : ℝ)^(1 / 20 : ℝ) < (q : ℝ))
    (hM : M.length ≤ 11) (hS : (smallMiddle z M).length ≤ j) (hH : H.length ≤ 3)
    {r : ℕ} (hMm : M.Sublist (middleFactors r (cutoff z) z))
    (hHm : ∀ t ∈ H, t ∈ highChoices z)
    (heq : n = ((a * M.prod) * H.prod) * q) :
    n ∈ residualCover x z j := by
  let F := finalPrimeFibre x ((z : ℝ)^(1 / 20 : ℝ))
  let S := smallMiddle z M
  let B := otherMiddle z M
  have hB : B.length ≤ 11 := (List.filter_sublist ..).length_le.trans hM
  have hs : ∀ p ∈ S, p ∈ smallChoices z := by
    intro p hp
    obtain ⟨hpM,hps⟩ := List.mem_filter.mp hp
    obtain ⟨hprime,hpy,_⟩ := middleFactors_mem (hMm.subset hpM)
    exact mem_insert_of_mem ((mem_intervalPrimes (by positivity)).mpr
      ⟨hprime,by exact_mod_cast hpy,of_decide_eq_true hps⟩)
  have hb : ∀ p ∈ B, p ∈ otherChoices z := by
    intro p hp
    obtain ⟨hpM,hps⟩ := List.mem_filter.mp hp
    obtain ⟨hprime,_,hpz⟩ := middleFactors_mem (hMm.subset hpM)
    exact mem_insert_of_mem ((mem_intervalPrimes (by positivity)).mpr
      ⟨hprime,of_decide_eq_true hps,by exact_mod_cast hpz⟩)
  have hm : 0 < (a * M.prod) * H.prod := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at heq
    omega
  have H0 : n ∈ F ((a * M.prod) * H.prod) := by
    rw [heq]
    exact mem_finalPrimeFibre hm hq hqT (heq ▸ hnx)
  have H1 : n ∈ factorCover F (a * M.prod) (List.replicate 3 (highChoices z, 1)) := by
    simpa using mem_factorCover_replicate_append F
      (S := highChoices z) (by simp [highChoices]) hH hHm (tail := []) H0
  have H2 : n ∈ factorCover F ((a * S.prod) * B.prod)
      (List.replicate 3 (highChoices z, 1)) := by
    rw [mul_assoc, small_other_prod]
    exact H1
  have H3 := mem_factorCover_replicate_append F (S := otherChoices z)
    (by simp [otherChoices]) hB hb H2
  have H4 := mem_factorCover_replicate_append F (S := smallChoices z)
    (by simp [smallChoices]) hS hs H3
  exact mem_factorCover_cons_of_mem F (s := (lowChoices z,1)) ha (by simpa using H4)

theorem residual_mem_cover :
    ∀ᶠ z : ℕ in atTop, ∀ e : ℕ, e = 2 ∨ e = 4 → ∀ n : ℕ,
      n ∈ counted 11 (z ^ e) (cutoff z) z →
      n ∉ smallIntegerDiscard (z ^ e) z → n ∉ oversizePowerMultiples (z ^ e) z →
      (middleFactors n (cutoff z) z).Nodup →
      (∀ p ∈ middleFactors n (cutoff z) z, p ∉ topChoices z) →
      n ∈ residualCover (z ^ e) z (if e = 2 then 1 else 2) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [residual_small_count, leave_factor_keeping_middle, upper_cutoff_admissible,
    eventually_gt_atTop (0 : ℕ), hJ.eventually (eventually_ge_atTop 2)] with z hzS hz hcut hz0 hj
  intro e he n hn hd₀ hd₁ hm ht
  have hS := hzS e he n hn hd₀ hd₁ hm ht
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
  have hHm : ∀ t ∈ H, t ∈ highChoices z := fun _ h => highFactors_mem_choices hnZ h
  rcases hz e he n hn hnear hd₁ 1 with ⟨q,hq,hqT⟩ | ⟨q,hq,hqT⟩
  · have hHr : (H.erase q).length ≤ 3 := List.erase_sublist.length_le.trans hH
    have hHrP : q * (H.erase q).prod = H.prod := List.prod_erase hq
    apply mem_residualCover_of_factors hn0 hnx ha' (highFactors_mem hq).1 hqT hM hS hHr
      (List.Sublist.refl _) (fun t h => hHm t (List.erase_sublist.subset h))
    conv_lhs => rw [← hprod, ← hHrP]
    ac_rfl
  · have hqM : q ∈ M := List.erase_sublist.subset hq
    have hMr : (M.erase q).length ≤ 11 := List.erase_sublist.length_le.trans hM
    have hmS : (smallMiddle z (M.erase q)).length ≤ _ :=
      ((List.erase_sublist (a := q) (l := M)).filter _).length_le.trans hS
    have hMrP : q * (M.erase q).prod = M.prod := List.prod_erase hqM
    apply mem_residualCover_of_factors hn0 hnx ha' (middleFactors_mem hqM).1 hqT hMr hmS hH
      List.erase_sublist hHm
    conv_lhs => rw [← hprod, ← hMrP]
    ac_rfl

/-- The good integers contribute at most O(x J^j (log J)^12 / L),
where j is one at the square and two at the fourth power. -/
theorem residualCover_card_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, ∀ (x j : ℕ), j ≤ 2 →
      ((residualCover x z j).card : ℝ) ≤ C * (x : ℝ) * J z ^ j *
        Real.log (J z) ^ 12 / L z := by
  let B : ℝ := 2 + |Real.log (Real.log 2)| + upperMassError / Real.log 2
  let D : ℝ := 1 + Real.log 4 + upperMassError
  let G : ℝ := 31 + upperMassError
  let F : ℝ := 20 * (Real.log 4 + 1)
  have he := upperMassError_nonneg
  have hB : 1 ≤ B := by
    dsimp [B]
    have h := div_nonneg he (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    linarith [abs_nonneg (Real.log (Real.log 2))]
  have hD : 0 < D := by
    dsimp [D]
    have h : 0 ≤ Real.log 4 := by positivity
    linarith
  have hG : 0 < G := by dsimp [G]; linarith
  have hF : 0 < F := by dsimp [F]; positivity
  have hB0 : 0 < B := by linarith
  refine ⟨F * (1201 * B^2 * G^11 * D^3), by positivity, ?_⟩
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  have hcov := tendsto_natCast_atTop_atTop.eventually markedProfile_card_le
  filter_upwards [hcov, upper_low_mass, upper_middle_mass, upper_high_mass, upper_medium_mass,
    hL.eventually (eventually_gt_atTop 0), hJ.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hJ).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1 : ℕ)] with z hz hlow hmid hhigh hother hLz hJz hlog hz₁
  intro x j hj
  change 1 ≤ Real.log (J z) at hlog
  have hlog0 : 0 ≤ Real.log (J z) := by linarith
  change slotMass (lowChoices z,1) ≤ _ at hlow
  have hJ1 : 1 ≤ J z := by linarith
  have hJ0 : 0 < J z := by linarith
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz₁
  have hη : eta z ≤ 1 := by unfold eta; exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ1)
  have hcut : (z : ℝ)^(eta z) ≤ z := Real.rpow_le_self_of_one_le hzR hη
  have hs : primeMass (cutoff z) ((z : ℝ)^(eta z)) ≤ primeMass (cutoff z) z := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h0,h1,h2⟩ := (mem_intervalPrimes (by positivity)).mp hp
      exact (mem_intervalPrimes (by positivity)).mpr ⟨h0,h1,h2.trans hcut⟩
    · intros
      positivity
  have hslot (a b : ℝ) (ha : 0 ≤ a) : ∀ p ∈ insert 1 (intervalPrimes a b), 0 < p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · decide
    · exact ((mem_intervalPrimes ha).mp hp).1.pos
  have hpad (a b : ℝ) : slotMass (insert 1 (intervalPrimes a b),1) ≤ 1 + primeMass a b := by
    simpa [primeMass, slotMass, one_div] using slotMass_insert_one_le (intervalPrimes a b)
  have ha : slotMass (smallChoices z,1) ≤ B * J z :=
    ((hpad _ _).trans (add_le_add_right (hs.trans hmid) 1)).trans
      (by dsimp [B]; linarith)
  have hb : slotMass (otherChoices z,1) ≤ G * Real.log (J z) :=
    ((hpad _ _).trans (add_le_add_right hother 1)).trans (by dsimp [G]; linarith)
  have hc : slotMass (highChoices z,1) ≤ D :=
    ((hpad _ _).trans (add_le_add_right hhigh 1)).trans (by dsimp [D]; linarith)
  have hn (s : FactorSlot) : 0 ≤ slotMass s := sum_nonneg fun _ _ => by positivity
  have H := hz x (lowChoices z,1) (smallChoices z) (otherChoices z) (highChoices z) j 11 3
    (fun p hp => by have h := (mem_Icc.mp hp).1; omega) (hslot _ _ (by positivity))
      (hslot _ _ (by positivity)) (hslot _ _ (by positivity))
  change ((residualCover x z j).card : ℝ) ≤ _ at H
  refine H.trans ?_
  have hFx : 0 ≤ F * (x : ℝ) / L z := by positivity
  have hmain :
      slotMass (lowChoices z,1) * slotMass (smallChoices z,1)^j *
        slotMass (otherChoices z,1)^11 * slotMass (highChoices z,1)^3 ≤
      (1201 * B^2 * G^11 * D^3) * J z^j * Real.log (J z)^12 := by
    calc
      _ ≤ (1201 * Real.log (J z)) * (B * J z)^j *
          (G * Real.log (J z))^11 * D^3 := by
        have h1 := hn (lowChoices z,1)
        have h2 := hn (smallChoices z,1)
        have h3 := hn (otherChoices z,1)
        have h4 := hn (highChoices z,1)
        gcongr
      _ = (1201 * B^j * G^11 * D^3) * J z^j * Real.log (J z)^12 := by
        rw [mul_pow B, mul_pow G]
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ (F * (x : ℝ) / L z) * ((1201 * B^2 * G^11 * D^3) * J z^j *
      Real.log (J z)^12) := mul_le_mul_of_nonneg_left hmain hFx
    _ = _ := by ring

#print axioms residual_mem_cover
#print axioms residualCover_card_eventually

end KiwiLean.P11a
